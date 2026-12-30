"""Verify the publication snapshot. Optionally materialize it and check an external manuscript."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,sys,zipfile,shutil

def check(ok,reason):
    if not ok: raise SystemExit(reason)
def digest(b):
    return hashlib.sha256(b).hexdigest()
def statements(path):
    statements={}
    for f in sorted(path.glob("*.tex")):
        s=f.read_text()
        for m in re.finditer(r'\\begin\{(theorem|prop|lemma|corollary)\}(.*?)\\end\{\1\}',s,re.S):
            body=m[2]
            label=re.search(r'\\label\{([^}]+)\}',body)
            keys=re.findall(r'\\cert\{(\w+)\}',body)
            check(label and keys, f"Missing label or certificate in {f} at offset {m.start()}")
            check(label[1] not in statements,'Duplicate statement '+label[1])
            statements[label[1]]=dict(links=keys,sha256=digest(' '.join(body.split()).encode()))
    return statements

def numbers(path):
    names=['measurements.tex','numerics.tex','application.tex','methods.tex','hardware.tex',
        'figures/cycle.tex','figures/phase-figure.tex','figures/interference.tex','figures/degree.tex']
    result={}
    for name in names:
        values=re.findall(r"\d+(?:\.\d+)?",(path/name).read_text())
        result[name]=digest(' '.join(values).encode())
    return result

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--build',type=Path,help='reconstruct in a new directory without changing the source files')
    parser.add_argument('--paper',type=Path,help='check a local Overleaf export')
    parser.add_argument('--revision',help='expected 40-digit Git commit for a ZIP download, defaults to checkout HEAD')
    a=parser.parse_args()
    base=Path(__file__).resolve().parent
    records=json.loads((base/'certificates.json').read_text())
    review=json.loads((base/'manifest.json').read_text())
    for name,h in review['files'].items():
        check(digest((base/name).read_bytes())==h,'Checksum changed for '+name)
    for k,item in records.items():
        src=base/item["source"]
        check(digest(src.read_bytes())==item["sha256"],'Certificate changed '+k)
        line=src.read_text().splitlines()[item["line"]-1]
        check(re.search(r'\b(?:theorem|lemma) +'+re.escape(item["decl"])+r'\b',line),'Moved declaration '+k)
    print(f"Checked {len(records)} declaration locations and {len(review['files'])} source hashes.")
    if a.paper:
        nums=numbers(a.paper)
        changed=[name for name,h in nums.items() if h!=review['numerics'][name]]
        check(not changed, 'Review changed numeric content in '+', '.join(changed))
        actual=statements(a.paper)
        old=review['statements']
        changed=sorted(k for k in set(old)|set(actual) if old.get(k)!=actual.get(k))
        check(not changed, 'Review statement or certificate changes for '+', '.join(changed))
        tex=(a.paper/'certificates.tex').read_text()
        pin=re.search(r'\\newcommand\{\\proofcommit\}\{([0-9a-f]{40})\}',tex)
        check(pin,'No pinned Git revision')
        expected=a.revision
        if not expected and (base/'.git').exists():
            expected=subprocess.check_output(['git','rev-parse','HEAD'],cwd=base,text=True).strip()
        if not expected and (base/'REVISION').exists():
            expected=(base/'REVISION').read_text().strip()
        check(expected, 'For a downloaded archive please supply --revision COMMIT')
        check(expected==pin[1], 'The paper references a different revision')
        check('github.com/jonas-stein/Coined-Quantum-Walks/blob/\\proofcommit/#1' in tex,'Repository URL changed')
        for k,it in records.items():
            token=r'proof@'+k+r'\endcsname{\sourceproof{'+it['source']+r'\#L'+str(it['line'])+'}'
            check(token in tex,'Incorrect GitHub link '+k)
        keys=set(re.findall(r'\\cert\{(\w+)\}','\n'.join(f.read_text() for f in a.paper.glob('*.tex'))))
        check(keys==set(records),'Missing or unregistered links '+str(keys^set(records)))
        print('Checked all statements and proof links against '+expected)
    if a.build:
        dest=a.build.resolve()
        dest.mkdir(parents=True,exist_ok=False)
        for z in ('Dependencies.zip','Experiments.zip'):
            with zipfile.ZipFile(base/z) as archive:
                for n in archive.namelist():
                    check(dest in (dest/n).resolve().parents,'Unsafe relative path')
                    archive.extract(n,dest)
        for name in review['benchmarks']:
            shutil.copyfile(base/name,dest/'Benchmarks'/name)
        for item in records.values():
            out=dest/item['path']
            out.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(base/item['source'],out)
        subprocess.run([sys.executable,'verify_all.py','--plan'],cwd=dest/'Lean',check=True)
        subprocess.run([sys.executable,'paper_tables.py'],cwd=dest/'Benchmarks',check=True)
        print('Reconstructed the source and experiment tree in',dest)
if __name__=='__main__': main()

"""Reproduce the two compilation tables and check reported finite comparisons."""
import csv, statistics as stats
from pathlib import Path
here=Path(__file__).parent
def read(name):
    with (here/name).open() as f:
        return list(csv.DictReader(f))
m=read("mesh.csv")
c=read("components.csv")
assert len(c)==len(m)==768
for a,b in zip(m,c):
    assert (a['graph'],a['coin'],a['T'])==(b['graph'],b['coin'],b['T'])
    assert int(b['base'])==min(int(a[k]) for k in ('direct','repeat','mesh_direct','mesh_repeat'))
    assert int(b['best'])==min(int(b[k]) for k in ('base','split_mesh','split_tree'))
    assert int(b['base_lb'])<=int(b['fixed_lb'])<=int(b['best'])
assert len({(x['graph'],x['coin'],x['T']) for x in c})==768
def first(g,k):
    v=[int(x['T']) for x in m if x['graph']==g and x['coin']==k and int(x['mesh_direct'])<int(x['mesh_repeat'])]
    assert v
    return str(min(v))+('*' if len(v)<33-min(v) else '')
def counts(r):
    return [sum(int(a[i])<int(a[j]) for a in r)
            for i,j in [('best','base'),('base','repeat_lb'),('best','repeat_lb')]]
print('Table III | graph, first strict mesh wins, improved, below stepwise bound before and after splitting')
expected={'star16':['4','4','2',61,84,91],'cycle16':['2','17','12',50,62,76],
 'path16':['2','16','2',62,64,92],'clique8':['10','10','7',0,41,41],
 'K4x8':['4*','6*','4*',42,62,77],'tree31':['16','16','13',76,6,51],
 'wheel12':['6','6','4',0,63,63],'mixed':['7','7','6',0,57,57]}
for name in expected:
    rows=[x for x in c if x['graph']==name]
    assert len(rows)==96
    v=[first(name,k) for k in ('flat','weighted','haar')]+counts(rows)
    print(name,*v)
    assert v==expected[name]
wins=[1-int(x['best'])/int(x['base']) for x in c if int(x['best'])<int(x['base'])]
print('Total',*counts(c),'median % among improvements',100*stats.median(wins))
assert counts(c)==[291,439,548] and round(100*stats.median(wins),1)==47.5
print('Table V | T, positive bounds, baseline median, best median, best maximum')
for t,expected in [(1,[24,2,2,3.6]),(8,[21,6.5,6.5,9.5]),(32,[20,7.5,6.5,9.5]),(0,[740,6.6,5.67,18.67])]:
    r=[x for x in c if int(x['fixed_lb'])>0 and (not t or int(x['T'])==t)]
    def ratios(k):return [int(x[k])/int(x['fixed_lb']) for x in r]
    v=[len(r),round(stats.median(ratios('base')),2),round(stats.median(ratios('best')),2),round(max(ratios('best')),2)]
    assert v==expected
    print(t or 'All',*v)
a=[x for x in c if x['graph']=='cycle16' and x['coin']=='weighted']
assert min(int(x['T']) for x in a if int(x['split_tree'])<2*int(x['T']))==10
assert int(a[9]['split_tree'])==16 and int(a[16]['split_tree'])==18
assert int(c[1]['split_tree'])==7 and int(c[1]['repeat_lb'])==10
assert sum(int(x['mesh_direct'])<int(x['mesh_repeat']) for x in m)==603
# Compare the two sources of depth savings separately, as in Appendix E.
bipartite={'star16','cycle16','path16','K4x8','tree31'}
two_color=[r for r in c if r['graph'] in bipartite]
other=[r for r in m if r['graph'] not in bipartite]
wins_by_coin={k:counts([r for r in c if r['coin']==k])[0]
              for k in ('flat','weighted','haar')}
assert wins_by_coin=={'flat':63,'weighted':115,'haar':113}
assert len(two_color)==480 and counts(two_color)[0]==291
assert len(other)==288 and sum(int(r['mesh_direct'])<int(r['mesh_repeat']) for r in other)==234
assert all(counts([r for r in c if r['graph']==g])[0]>0 for g in bipartite)
extra=[r for r in c if int(r['best'])<int(r['repeat_lb'])<=int(r['base'])]
assert len(extra)==109 and sum(r['graph']!='star16' for r in extra)==102
print('Appendix E | improvements by coin',wins_by_coin)
print('Numerical consistency checks passed.')


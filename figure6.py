"""Write the five data series in Fig. 6 to standard output as CSV."""
import csv
import sys
from pathlib import Path


def load(filename):
    with (Path(__file__).parent / filename).open(newline="") as stream:
        return {int(r["T"]): r for r in csv.DictReader(stream)
                if r["graph"] == "cycle16" and r["coin"] == "weighted"}


mesh = load("mesh.csv")
blocks = load("components.csv")
times = range(1, 33)
assert set(mesh) == set(blocks) == set(times)
rows = [(t, int(mesh[t]["repeat"]), int(mesh[t]["direct"]),
         int(mesh[t]["mesh_direct"]), int(blocks[t]["split_tree"]),
         int(blocks[t]["fixed_lb"])) for t in times]
assert [min(r[0] for r in rows if r[i] < r[1]) for i in [2, 3, 4]] == [30, 17, 10]
assert rows[9] == (10, 20, 59, 33, 16, 4)
writer = csv.writer(sys.stdout)
writer.writerow(["T", "repeat", "direct", "mesh_direct", "split_tree", "fixed_lb"])
writer.writerows(rows)

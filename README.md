# Depth-Optimal Circuits for Coined Quantum Walks on Arbitrary Graphs

This repository contains the Lean proofs and reproducible experiments for the paper. Each linked Lean declaration is a regular source file at the top level. Dependencies.zip supplies the rest of the Lean project. The main benchmark scripts and CSV files are at the top level. Experiments.zip holds the remaining numerical code, graph inputs, tables and replication instructions. The manuscript is maintained separately in Overleaf.

## Reproduce Figure 6 and Tables III and V

Run these commands at the repository root with Python 3. The quick checks use only the standard library.

    python3 figure6.py > figure6.csv
    python3 paper_tables.py

[figure6.py](figure6.py) extracts the weighted 16-cycle at times 1 through 32 from [mesh.csv](mesh.csv) and [components.csv](components.csv). Plot the five columns against T. The direct methods check for permutations before synthesizing a dense circuit. All depths count logical layers with unrestricted connectivity and no ancillas.

| Column | Curve | Layers at T = 10 |
| --- | --- | ---: |
| repeat | Repeated one-step circuit | 20 |
| direct | Full QR | 59 |
| mesh_direct | Full mesh | 33 |
| split_tree | Components, with a tree for a reflection when shorter | 16 |
| fixed_lb | Lower bound on the final unitary at error 0.01 | 4 |

The first strict improvements over repetition occur at 10 steps for components, 17 for the mesh and 30 for QR. The dashed curve concerns the final unitary. Compare with repeat_lb in components.csv for the lower bound on exact stepwise circuits.

[paper_tables.py](paper_tables.py) checks all 768 joined records from 24 static walks at 32 horizons. It verifies the graph and coin breakdowns in Section V and Appendix E. These are numerical comparisons with floating-point tolerances. The 32 horizons for each walk reuse the same coins.

## Regenerate the data

Use a fresh build directory. The following commands were tested with Python 3.12.16 and the versions in [requirements.txt](requirements.txt). Install the requirements in a Python environment of your choice. The scripts write results inside the reconstructed copy.

    python3 -m pip install -r requirements.txt
    python3 reproduce.py --build build
    cd build/Benchmarks
    export OPENBLAS_NUM_THREADS=1
    python3 bench.py
    python3 mesh.py
    python3 components.py
    python3 paper_tables.py
    python3 figure6.py > figure6.csv

Run check_transfer.py, check_blocks.py and encounters.py in the same folder for the finite-tree, block and routing checks. The build also supplies Experiments/README.md for routing and phase discrimination, Baselines/README.md for reflection circuits, and Numerics for auxiliary tests. These experiments simulate circuits and schedules without device access.

## Reconstruct and verify

Start at the repository root. Skip the first command if you reconstructed the project above.

    python3 reproduce.py --build build
    cd build/Lean
    lake update
    lake exe cache get
    lake env python3 verify_all.py

The first command validates source digests, declaration names, line numbers and the import graph. The subsequent commands require elan, Lean 4.19.0 and mathlib v4.19.0. The main verifier uses fresh project objects, audits the import closure of the linked theorems and then runs the separate checks in Short. Older logs are historical records of incremental runs. Use verify_all.py to test the current snapshot. Set WALKS_JOBS to control the number of simultaneous Lean workers. The scripts in Short are separate checks of the phase construction, a conditional estimate and integer crossovers. They do not prove every step of the shorter approximation. The benchmark results and implications of external universality results are outside the Lean audit.

## Keep the manuscript aligned

Run the following command at the root of a clean checkout after exporting Overleaf to a separate local folder.

    python3 reproduce.py --paper /path/to/overleaf-export

For a GitHub download without Git metadata or that file, pass --revision followed by the full commit hash. The checker compares the revision, target declarations, hashes, statement labels, statement text, links and numerical fingerprints of the empirical sections and plots. A changed statement calls for human review of its hypotheses and proof. This check cannot decide semantic equivalence. After a reviewed proof change, update certificates.json and the hashes in manifest.json, commit the replication files, and pin the resulting commit and line numbers in the external certificates.tex. Recheck the export. Keep the manuscript outside this repository.

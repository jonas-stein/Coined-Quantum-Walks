# Coined quantum walks

Private replication materials for *Depth and Workspace for Coined Quantum Walks*. Each linked Lean declaration is a regular source file at the top level. Dependencies.zip supplies the rest of the Lean project. The main benchmark scripts and CSV files are at the top level. Experiments.zip holds the remaining numerical code, graph inputs, tables and replication instructions. The manuscript is maintained separately in Overleaf.

## Reconstruct and verify

Use Python 3.10 or later. Choose an unused directory for the build.

    python3 reproduce.py --build build
    cd build/Lean
    lake update
    lake exe cache get
    lake env python3 verify_all.py

The first command validates source digests, declaration names, line numbers and the import graph. The subsequent commands require elan, Lean 4.19.0 and mathlib v4.19.0. The main verifier uses fresh project objects, audits the import closure of the linked theorems and then runs the separate checks in Short. Older logs are historical records of incremental runs. Use verify_all.py to test the current snapshot. Set WALKS_JOBS to control the number of simultaneous Lean workers. The scripts in Short are separate checks of the phase construction, a conditional estimate and integer crossovers. They do not prove every step of the shorter approximation. The benchmark results and implications of external universality results are outside the Lean audit.

## Replicate the evaluations

For a quick check, run python3 paper_tables.py directly in this checkout. Only the Python standard library is needed. It verifies all 768 joined records and checks the reported tables. The reconstruction step runs the same consistency test.

From build/Benchmarks, install the packages in requirements.txt, set OPENBLAS_NUM_THREADS=1, and run bench.py, mesh.py, components.py and paper_tables.py in that order. Each script is run with Python 3. See the directory's README for the individual checks and the supplementary transfer and encounter tests. The expected sample has 768 targets, with 291 strict improvements. The median reduction among those improvements rounds to 47.54 percent.

See build/Experiments/README.md for routing and phase discrimination, build/Baselines/README.md for reflection circuits, and build/Numerics for auxiliary tests. Use a fresh working copy for reruns since the scripts write their output files in place. The experiments simulate circuits and schedules without device access.

## Keep the manuscript aligned

Run the following command at the root of a clean checkout after exporting Overleaf to a separate local folder.

    python3 reproduce.py --paper /path/to/overleaf-export

The supplement includes a REVISION file. For a GitHub download without Git metadata or that file, pass --revision followed by the full commit hash. The checker compares the revision, target declarations, hashes, statement labels, statement text, links and numerical fingerprints of the empirical sections and plots. A changed statement calls for human review of its hypotheses and proof. This check cannot decide semantic equivalence. After a reviewed proof change, update certificates.json and the hashes in manifest.json, commit the replication files, and pin the resulting commit and line numbers in the external certificates.tex. Recheck the export. Keep the manuscript outside this repository.

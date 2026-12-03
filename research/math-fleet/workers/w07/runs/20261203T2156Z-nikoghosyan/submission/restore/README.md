# Restore the accepted Nikoghosyan circumference proof

This archive reproduces clean Git commit `a38596dbf8be980d8fd6599bf611e9c8e8fe828a` over canonical parent `8e7c7ab12b4000afbb3ef2ad95b55d396d937bfd` in `lefttosolve2/open-math-agents`. The single added file is `proofs/Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.lean`.

Extract the archive and run the command below. Supply a local SHA-1 Git checkout containing the parent commit and its trees. A blob-filtered checkout suffices. The script uses a temporary Git index and installs the verified commit, tree and proof blob in the local object database. It leaves branch references, working files and the normal index untouched.

```sh
python3 restore_checked_commit.py /path/to/open-math-agents
```

Success prints `a38596dbf8be980d8fd6599bf611e9c8e8fe828a`. The archive includes the unaltered official checker verdict, the command receipt, the independent source review, and the check connecting the eight staged input blobs to the canonical parent.

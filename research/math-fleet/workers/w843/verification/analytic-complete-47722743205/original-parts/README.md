# Exact original successful compiler archive

These 30 parts concatenate byte-for-byte to the original GitHub Actions ZIP for run 47722743205, job 146313932460, artifact 16023962440. The total is 30,661,395 bytes. SHA-256 is `a1a456cb8974e69f50c0c625b79a16d1e29b72b9d2bfe7a6d19afdf5a76b53ee` and the whole-file Git blob is `11b0d6387f86ac399a78f42579a537ee0c102232`.

Run `python3 verify_parts.py` in this directory. It reconstructs the archive in a temporary file, verifies every part and the complete SHA-256, tests every ZIP CRC, and checks all 50 original object and stdout hashes plus all 29 standard-axiom reports. The original successful local reconstruction receipt is `reconstruction.json`.

To retain the ZIP as a normal file, concatenate `original.zip.part000` through `original.zip.part029` in that order. Their zero-padded names also permit `cat original.zip.part??? > original.zip` in a POSIX shell. Every part has its exact length, Git blob and SHA-256 recorded in `parts-manifest.json`.

The archive retains the original sources, compiled objects, raw logs, commands, compiler identity and auxiliary diagnostic exactly as emitted by the successful 50-module run.

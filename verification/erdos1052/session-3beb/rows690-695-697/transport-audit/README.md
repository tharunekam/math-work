# Raw-byte archival audit: original rows690 and695

**No correction is required.** Both original receipt subtrees preserve their expected raw payload bytes. This review changes no proof, receipt, source, shared branch or historical commit, and executes no Lean command.

| Row | Original archive commit | Exact subtree | Remote leaves | ZIP-backed leaves | ZIP members checked |
| --- | --- | --- | ---: | ---: | ---: |
|690|bac2d2d9f1e087ac540c2b896c3de0d84a307674|1a56c375c83459faff9c0087e7d444a8bb48783a|306|294|330|
|695|0b079b15deec78899472c37bf563a673b20aa65b|fc75738ce0d3a52443c6f84da4d2a312c0ab1205|273|264|330|

Every remote leaf matches its authoritative raw-byte SHA256, byte count and Git blob identity. All modes are100644. Row695's272 manifest-listed files plus its explicitly self-excluded manifest cover all273 leaves. Four manifest records outside that archived subtree are outside this narrow check. Nine row695 metadata files were retrieved independently by their Git blob identities; their exact bytes agree with the manifest. All ZIP member reads passed CRC and complete inventory comparisons. All26 row690 and11 row695 directory Git hashes were independently reconstructed; both commit-to-subtree bindings were verified.

## The carriage-return check

Row695 `artifact-text/setup/runtime.log` already retains its correct832 bytes,5 carriage returns and8 line feeds. Its SHA256 is `30c551ea983798dc9e214feb41c8d7d74b3e647e25b005c6ac1aad71837d2795`; its Git blob is `ccdc3f359ec7843b02d89166b66920162c6d9512`. Universal-newline conversion would produce the different blob `16ecc78604c68adfb785599d98af855aa6a685bf`, which is absent at this path.

Row690's306 archived leaves contain no carriage returns. That archive did not include setup/runtime.log as a standalone leaf. Its complete authenticated330-member ZIP inventory does preserve the original runtime.log digest, and the locally retained ZIP confirms the832-byte5CR/8LF original. The inventory and retained source/object/checker evidence are correct.

## Evidence and reproduction

The two already authenticated ZIPs were read locally, without downloads or extraction. Their SHA256s remain `34f211639387b95a01a21cb57e3cc059b7240c4119954acfce0b6db9d4d6f018` for690 and `59b5aa09dc07e8feb57e573363c01bd9901e8e3fcd27ee576cfc368e92b25e38` for695. Payloads were compared as bytes, without `read_text()` normalization. The upload envelope was never used as the authoritative content manifest.

Complete per-file records are in row690-raw-byte-review.json and row695-raw-byte-review.json. Remote inventories and original695 manifests are in remote-inputs.json; immutable commit/tree links are in commit-and-tree-bindings.json. The two Python scripts reproduce the native raw-byte checks from the retained original local inputs and ZIPs. All historical proof verdicts and source bytes remain unchanged.


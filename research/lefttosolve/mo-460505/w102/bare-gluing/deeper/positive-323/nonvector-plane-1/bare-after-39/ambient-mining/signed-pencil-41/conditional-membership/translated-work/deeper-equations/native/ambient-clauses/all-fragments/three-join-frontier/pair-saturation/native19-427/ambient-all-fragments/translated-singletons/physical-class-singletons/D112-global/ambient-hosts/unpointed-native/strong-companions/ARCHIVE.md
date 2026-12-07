The 931,195-byte orientation catalogue is stored losslessly as signed-families.txt.xz.base64. Run the following in this directory to restore it and check every archived research artifact.

```sh
base64 -d signed-families.txt.xz.base64 | xz -d > signed-families.txt
sha256sum -c CHECKSUMS.sha256
```

The original instance checked by the companion filter is full-unpointed.txt, SHA-256 fb73a8560ce5b1c4831a50f2bb7119382bf6066cdee0ab20487f08fe51ab34d7. The geometric test expects the original pilot files under ../../restored-native-pilot relative to its own script. They can be restored into that location or the single pilot path in the verification scripts can be supplied to match a local checkout.

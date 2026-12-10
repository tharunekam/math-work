# Preserved partial native outputs

The ten parts reconstruct the 9,916,445-byte archive with SHA256 `125afea0591e2b6a7065e21d29097ffef743502b57437e5e79912898b7eef33c`. It contains92 verified members for three completed canonical modules and the separately passed QR module. It is an incomplete local original replay and does not supply the complete hosted native closure.

All parts were uploaded, their returned Git object SHAs checked, and the full stream reassembled and verified before executor replacement. The original manifest file was lost with the workspace; this reconstructed manifest retains every exact part Git SHA/size and the whole archive SHA256 from the successful tool handoff.

Run `python3 reconstruct.py` to check all parts without creating an archive. To create a new output file, run `python3 reconstruct.py --output ../local-attempt2-partial-native.tar.gz`. Existing files are not overwritten. The hosted original proof acceptance is documented separately in the already-committed source/receipt packet atce463fc.

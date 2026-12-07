# An entire first-level region in pole cone 299

For the original Vega16 capacity-price representative 299, the minimum unordered energy of a physical half is at most 1/50 throughout its closed first-level pulling region with original row 31. The proof uses 893 actual physical generators, including the original pulling apex at ray 615. Their linear rank is 16, so the normalized region has dimension 15. This supersedes the earlier ten certified subregions inside this first-level region.

The exact positive mixture has 153 assignments of doubled physical halves. Reconstructing the original cone from its physical mask 192 gives 5,638 rays. The 399,171 polarized inequalities for the selected 893 all pass, with least integer residual zero. The exact sum of policy multiplicities is preserved as a decimal integer in the replay JSON. The source argument is unchanged under positive rescaling: multiply each polarized inequality by the product of the two nonnegative cone coefficients; the resulting mixture contains an admissible half with cost at most 1/50 of squared total mass.

The graph automorphism permuting the coordinates by (5,4,3,2,1,0,7,6,12,11,10,9,8,13,14,15) maps the boundary on row 31 to the boundary on row 32 and maps apex 615 to ray 616. By transport this certificate also covers the cone defined by that reflected boundary and ray 616. The official pulling cone on row 32 instead uses apex 615; it requires its own verification.

The exact literal compressed input has SHA256 fb5e0eab5035d685f8c582e9ddd5263b14c0c1dcaedea482808d8ad0f3364467 (464,640 gzip bytes). Its decompressed JSON SHA256 is 55e1c522cd7a6bf2ad42447b278f86c0ab27375208bac6723c65c2a755f195e7. The mathematical source uses base64 to transport those exact bytes.

    node verify-pole-original-large-literals.mjs 299 pole-299-facets-31-exact.json.gz.b64

The verifier reconstructs the original graph and all generators from the independently registered skeleton input, reconstructs the deterministic face flag, checks each capacity and its required half mass, and uses arbitrary-size integers for the mixture and every coefficient comparison. It also accepts corresponding genuine literal packets for representative 297, including the previously verified row 16 as a regression check.

import hashlib, json, os, pathlib, re, shutil, subprocess, time

base = pathlib.Path.cwd()
results = base / "results"
formal = base / "formal"
source_commit = "8b521c86ade8123b8c6bfae55b35451232660c0e"
modules = [
  {
    "module": "FiveDoubleCoverBase",
    "bytes": 2266,
    "git_blob": "5390b9d6c317eb3e8031030a70d7132dbf0892cb",
    "sha256": "10b5d894e8edbe89a2ca4b3271e5c4f1b482c06b2d9ad25078dea53abc216570",
    "expected_audits": 2,
    "audit_names": [
      "doubleCoverMap_surjective",
      "doubleCoverMap_kernel"
    ]
  },
  {
    "module": "FiveOddDomain",
    "bytes": 1205,
    "git_blob": "93ed0bbfbdf8d141b578904966cf063202dc3e6b",
    "sha256": "50e12636dc428cd2e5adb433271c0b62ba7c323cc790d0f1d5c2ceeb04e002e5",
    "expected_audits": 1,
    "audit_names": [
      "odd_chart_domain"
    ]
  },
  {
    "module": "FiveGenericOddPoints",
    "bytes": 4682,
    "git_blob": "9c984a2c925ce7710d4c43df503f431a2db3eaf2",
    "sha256": "bc82b214f58e769d8f2eb0ed092fa92e568770148cef0fefdf1e90bf0f38602a",
    "expected_audits": 2,
    "audit_names": [
      "point_kernel",
      "maximal_is_point"
    ]
  },
  {
    "module": "FiveRealCorrespondencePolynomials",
    "bytes": 7194,
    "git_blob": "3da9ec38789148c04ca7d38011eab3183a3f552f",
    "sha256": "16bf6196d9d935942d472258d1641e772f607ac5dbb8189b81dbbbcf0096b568",
    "expected_audits": 5,
    "audit_names": [
      "frey_scale_to_kumar_mukamel",
      "correspondence_scale",
      "ordinate_numerator_square",
      "second_ordinate_on_curve",
      "second_ordinate_naturality"
    ]
  },
  {
    "module": "FiveRealCorrespondenceNorm",
    "bytes": 6572,
    "git_blob": "4d6147ec1984b59dea2421cf69079a0d8477b8e2",
    "sha256": "089da6191dfeda72de90b2122bf02b57ad9dda6db2f41cf00b388ef7b218d860",
    "expected_audits": 7,
    "audit_names": [
      "denominator_norm",
      "denominator_difference",
      "denominator_nonzero_of_norm",
      "second_ordinate_on_curve_of_norm",
      "weighted_denominator_difference",
      "constant_form_trace",
      "linear_form_trace"
    ]
  },
  {
    "module": "FiveRealCorrespondenceGeneric",
    "bytes": 4261,
    "git_blob": "fc1e177e5a9c0f2444454392eb0802f52dccc9d5",
    "sha256": "9649d6b6be446e409ee22d216121555f6cc61125f11b4182a11c30f09cfb256a",
    "expected_audits": 5,
    "audit_names": [
      "generic_abscissa_nonzero",
      "generic_norm_factor_nonzero",
      "embedded_norm_factor_nonzero",
      "generic_projection_denominator_nonzero",
      "generic_correspondence_no_constant_root"
    ]
  },
  {
    "module": "FiveRealCorrespondenceTranscendence",
    "bytes": 2116,
    "git_blob": "3ef836eb5ee98a3aeb98dd14c7c6aae48a22b144",
    "sha256": "2a71a219eafb17a743fea64825b5c956273241ae36419b35c42da5596e228d93",
    "expected_audits": 2,
    "audit_names": [
      "algebraic_element_is_constant",
      "generic_correspondence_root_transcendental"
    ]
  },
  {
    "module": "FiveCurveGenericEvaluation",
    "bytes": 3793,
    "git_blob": "0528c5b96c73ce5f5159b58bd2fb07ad814d8e45",
    "sha256": "14ff28c481bc94f8a324b3fe527e4ab5749fb6caddb0a790365574ba01294e0d",
    "expected_audits": 7,
    "audit_names": [
      "curveEvaluation_polynomial",
      "curveEvaluation_scalar",
      "curveEvaluation_xcoord",
      "curveEvaluation_ycoord",
      "curveEvaluation_injective",
      "curveFunctionMap_coordinate",
      "curveFunctionMap_injective"
    ]
  },
  {
    "module": "FiveRealCorrespondenceProjection",
    "bytes": 5269,
    "git_blob": "f071634320366e634a9fae4122a9744d4bea8c7c",
    "sha256": "b3f69d598f96dfee3da0e7303d55e577e5929c51a37de39c101bffa81b5c1086",
    "expected_audits": 4,
    "audit_names": [
      "embedded_curve_point",
      "embedded_frey_evaluation",
      "generic_second_projection_point",
      "exists_generic_second_function_map"
    ]
  },
  {
    "module": "FivePolynomialSquareGap",
    "bytes": 2909,
    "git_blob": "01abb6f25a880839766b71efd0f4602ef88667ea",
    "sha256": "743a11f016fb7e5a3c8ede1347c11389248f549e200d917605aef25a39d00fed",
    "expected_audits": 1,
    "audit_names": [
      "square_degree_six_coefficient_gap"
    ]
  },
  {
    "module": "FiveCorrespondenceDiscriminant",
    "bytes": 5828,
    "git_blob": "ab12170828dbbe945f673597bdc6d24f16bd781f",
    "sha256": "bc34c70ee9543dc159d5596cbbd6ba0c6d7db52942a3d240234e00be4cda7047",
    "expected_audits": 5,
    "audit_names": [
      "correspondence_discriminant_components",
      "correspondence_discriminant_norm_value",
      "correspondence_discriminant_norm_polynomial",
      "discriminant_norm_extreme_coefficients",
      "correspondence_discriminant_norm_not_square"
    ]
  },
  {
    "module": "FiveFractionSquareNorm",
    "bytes": 3253,
    "git_blob": "b32725979e456a41baf905334576e119108e1fed",
    "sha256": "a7546229f528cb5258b34d0eabe5a17880ae70e12744339ed080949412ba62d7",
    "expected_audits": 2,
    "audit_names": [
      "fraction_square_reflects",
      "quadratic_fraction_square_norm"
    ]
  },
  {
    "module": "FiveCorrespondenceIrreducible",
    "bytes": 7093,
    "git_blob": "ba2371e56329006065484f6fe237edef8454e58f",
    "sha256": "b5cc05d05f41aef43717ca54193633056020bfc001e1f6116efa7b9566574e51",
    "expected_audits": 5,
    "audit_names": [
      "coordinate_discriminant_norm",
      "coordinate_discriminant_eq",
      "function_field_discriminant_nonsquare",
      "quadratic_irreducible_of_discriminant_nonsquare",
      "frey_function_correspondence_irreducible"
    ]
  },
  {
    "module": "FiveRealCorrespondenceField",
    "bytes": 5634,
    "git_blob": "853ad293a0d87bd985493f20c119075dbbf3f840",
    "sha256": "02a85c127196f5d8b956d4381dae9be3589a5da550f581c080d36cfebdabf8a2",
    "expected_audits": 5,
    "audit_names": [
      "function_correspondence_irreducible",
      "function_correspondence_degree",
      "function_correspondence_finite",
      "function_correspondence_finrank",
      "frey_two_function_projections"
    ]
  },
  {
    "module": "FiveRealCorrespondenceBoundary",
    "bytes": 2345,
    "git_blob": "948b541967bbcdd4a7526e464f935af3f10f525c",
    "sha256": "29df8533cbf1ce7a0d4daac948fd4c7cef54a906034453262c8795002b310416",
    "expected_audits": 6,
    "audit_names": [
      "boundary_point_on_curve",
      "boundary_correspondence_zero",
      "boundary_denominator_zero",
      "boundary_numerator_value",
      "boundary_norm_factor_value",
      "boundary_norm_factor_nonzero"
    ]
  },
  {
    "module": "FiveCurveFunctionExt",
    "bytes": 1934,
    "git_blob": "5142e5a42c57c32bca2a5c7a530ccd078f69c3e1",
    "sha256": "212918a0d2a74070c1a855120fb9c5aef9693fe2ae6725e24cfac48ef68183a1",
    "expected_audits": 1,
    "audit_names": [
      "curve_function_hom_ext"
    ]
  },
  {
    "module": "FiveCurveCoefficientAction",
    "bytes": 4694,
    "git_blob": "cfbe542bf470d78cce11d5d2a9d0c4bda15ee391",
    "sha256": "5206fe29f097cec7e14a4938b6f0b206966ebbd0021f5ae462d7af72f24e18cb",
    "expected_audits": 3,
    "audit_names": [
      "coefficient_curve_coordinates",
      "coefficient_function_field_order",
      "coefficient_function_field_integral"
    ]
  },
  {
    "module": "FiveRealCorrespondenceAction",
    "bytes": 3953,
    "git_blob": "3db9cf028747304bd4e39ad206fe6f83f45922e7",
    "sha256": "f55d38b54500dccd21b9dca5ebd6f952b149d85974aa23087aa33e22cde1c825",
    "expected_audits": 4,
    "audit_names": [
      "coefficient_function_coordinates",
      "function_correspondence_coefficient_fixed",
      "correspondence_coefficient_first_projection",
      "correspondence_coefficient_root"
    ]
  },
  {
    "module": "FiveRealCorrespondenceEquivariance",
    "bytes": 5088,
    "git_blob": "5941a31e8ba94ee589e75ae83455bddadb757694",
    "sha256": "5ced71b58b11a0ccc4328ef316a1b8921911d68b72bdf6333fc1f8baa8e7ce8f",
    "expected_audits": 3,
    "audit_names": [
      "correspondence_coefficient_coordinates",
      "correspondence_coefficient_second_ordinate",
      "correspondence_second_projection_equivariant"
    ]
  },
  {
    "module": "FiveRealCorrespondenceScaled",
    "bytes": 6998,
    "git_blob": "26155fd08454d9f071b69ac0c60dc9b4a5561517",
    "sha256": "1f0a67f42a69d908f6b336f9c28617cc4c940fc0d974075cabb1dcc69c5f055b",
    "expected_audits": 9,
    "audit_names": [
      "real_root_uniformizer_factor",
      "correspondence_scaled_identity",
      "denominator_scaled_identity",
      "ordinate_scaled_error_identity",
      "scaled_correspondence_residue",
      "scaled_correspondence_two_residues",
      "scaled_denominator_residue",
      "normalized_ordinate_residue",
      "normalized_ordinate_error"
    ]
  },
  {
    "module": "FiveRealCorrespondenceDerivative",
    "bytes": 2092,
    "git_blob": "de5bf6ba896b6ac25ba3163a437025fd61ce3fd1",
    "sha256": "fe8cacd06d1304ae37791b608fb332233e74024fd819e2fde34d640d63d0263b",
    "expected_audits": 4,
    "audit_names": [
      "real_root_tame_uniformizer",
      "cyclotomic_five_uniformizer",
      "frey_derivative_scaled",
      "real_root_quotient_residue"
    ]
  },
  {
    "module": "FiveCorrespondenceReversePolynomial",
    "bytes": 5097,
    "git_blob": "3dc73804b9530aee87e15b877a485dac96d4ea41",
    "sha256": "a540c48a9e61f4471bd3d713fb74853de6241ba26ba04f10e3f3ad6e9560c4c9",
    "expected_audits": 6,
    "audit_names": [
      "reverse_polynomial_certificate",
      "reverse_correspondence_root",
      "reverse_polynomial_coeff_six",
      "reverse_polynomial_aeval",
      "reverse_polynomial_degree",
      "correspondence_first_abscissa_isAlgebraic"
    ]
  },
  {
    "module": "FiveFunctionFieldGenerators",
    "bytes": 3168,
    "git_blob": "df41592ebf5fbb10e06ebf50b3cbd4c287232683",
    "sha256": "ff564e0918b89261c8a27e4ecc7152667fd17ab698cb398ae3bfa77c23099f7b",
    "expected_audits": 2,
    "audit_names": [
      "curve_function_image_mem",
      "adjoinRoot_field_eq_top"
    ]
  },
  {
    "module": "FiveCorrespondenceSecondFinite",
    "bytes": 7821,
    "git_blob": "aa9ef351c95d9c305ab60387d64693a444c54a7e",
    "sha256": "536623df4dfc143ca2c560405d7e6e18b270c586736ff0337498e563e47eed27",
    "expected_audits": 2,
    "audit_names": [
      "frey_second_projection_finite",
      "frey_two_finite_function_projections"
    ]
  },
  {
    "module": "FiveRealCorrespondenceSaturation",
    "bytes": 5969,
    "git_blob": "4a9baaeac0abbd43d948f98e71aecb06511d6ae0",
    "sha256": "8245dc04013a9d999770bba57a6000be5b8d7a3f52b46a260ea575676a488f87",
    "expected_audits": 11,
    "audit_names": [
      "saturated_relation_identity",
      "saturated_boundary_value",
      "conjugate_boundary_correspondence",
      "conjugate_boundary_denominator",
      "conjugate_boundary_numerator",
      "saturated_relation_of_generic",
      "generic_correspondence_iff_saturated",
      "saturated_boundary_necessary",
      "conjugate_boundary_abscissa",
      "saturated_finite_boundary_abscissa",
      "conjugate_boundary_second_ordinate"
    ]
  },
  {
    "module": "FiveMoveInfinityPolynomial",
    "bytes": 3601,
    "git_blob": "62b38157ad6a1a9fd4146e9f9fc0cdc5a1990474",
    "sha256": "bc6aa7167655b198cfcc25f96c49b3d42e6331f5ee6fad793e2c83c5a3fd573d",
    "expected_audits": 3,
    "audit_names": [
      "quintic_tail_factor",
      "normalized_tail",
      "point_tail_relation"
    ]
  },
  {
    "module": "FiveMoveInfinityHensel",
    "bytes": 4749,
    "git_blob": "775470dbabdca1adc65536bf07aa4f8a74d60095",
    "sha256": "f221b4c6bb751dfaf0d6ae5f96b986fc4c624ca977a60eaddacd91672ebe6cd5",
    "expected_audits": 3,
    "audit_names": [
      "tail_normalized_monic",
      "lift_simple_roots",
      "moved_tail_splits"
    ]
  },
  {
    "module": "FiveRealCorrespondenceLocalRoots",
    "bytes": 8183,
    "git_blob": "a475c9a4ff146ed28a3279df5a57cd9fe9563673",
    "sha256": "a305e5c83fcef6849245d9246620d633014016b02c3e48a2d89b802070a9a04c",
    "expected_audits": 6,
    "audit_names": [
      "scaled_polynomial_eval",
      "scaled_polynomial_reduction",
      "scaled_polynomial_leading_unit",
      "normalized_scaled_reduction",
      "normalized_scaled_monic",
      "scaled_correspondence_splits"
    ]
  },
  {
    "module": "FiveRealCorrespondenceLocalOrdinates",
    "bytes": 6381,
    "git_blob": "af044079adc1f40463cd94cf9441552c9e614dde",
    "sha256": "d0902224f103e46eb86af23cd5defbc79ad86038644a22766d0ef52665643468",
    "expected_audits": 8,
    "audit_names": [
      "integral_second_ordinate_equation",
      "integral_second_ordinate_numerator",
      "chosen_center_coordinate",
      "chosen_center_derivative",
      "scaled_root_denominator_unit",
      "integral_second_ordinate_residue",
      "chosen_center_residue",
      "normalized_branch_residue"
    ]
  },
  {
    "module": "FiveRealCorrespondenceLocalPoints",
    "bytes": 6236,
    "git_blob": "e7909537cd9904663c5ab815de4f4a0e31ac7165",
    "sha256": "01f0db174935a3cafb8c7a49140e7d63a0b00f4c10288e175db9631c62fe8a50",
    "expected_audits": 2,
    "audit_names": [
      "mapped_integral_second_ordinate",
      "local_correspondence_branches"
    ]
  }
]
actual_commit = subprocess.check_output(
    ["git", "-C", str(base / "proof"), "rev-parse", "HEAD"], text=True).strip()
assert actual_commit == source_commit, (actual_commit, source_commit)
lean = pathlib.Path(shutil.which("lean")).resolve()
lake = lean.parent / "lake.exe"
assert lean.name.lower() == "lean.exe" and lake.is_file()
version = subprocess.check_output([str(lean), "--version"], text=True)
assert "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version
assert "windows" in version.lower()
compiler = {"lean": str(lean), "lake": str(lake), "version": version,
            "lean_sha256": hashlib.sha256(lean.read_bytes()).hexdigest(),
            "lake_sha256": hashlib.sha256(lake.read_bytes()).hexdigest()}
(results / "native-compiler.json").write_text(
    json.dumps(compiler, indent=2), encoding="utf-8")

failures = []
for row in modules:
    module = row["module"]
    expected_blob = row["git_blob"]
    expected_sha = row["sha256"]
    expected_audits = row["expected_audits"]
    source_path = base / "proof" / os.environ["SOURCE_DIR"] / (module + ".lean")
    data = source_path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert blob == expected_blob
    assert hashlib.sha256(data).hexdigest() == expected_sha
    assert not re.search(rb"\b(?:sorry|admit|axiom|unsafe)\b", data)
    assert data.count(b"#print axioms ") == expected_audits
    assert not re.search(rb"(?m)^\s*(?:module|public import|public section)\b", data)
    (formal / (module + ".lean")).write_bytes(data)
    (results / (module + ".lean")).write_bytes(data)

    output = pathlib.Path(".lake/build/lib/lean") / (module + ".olean")
    (formal / output).parent.mkdir(parents=True, exist_ok=True)
    command = [str(lake), "env", str(lean), "-j2", "-M7500",
               "-DwarningAsError=true", "-o", str(output), module + ".lean"]
    started = time.monotonic()
    process = subprocess.Popen(command, cwd=formal, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT)
    harness_exit = None
    try:
        stdout, _ = process.communicate(timeout=240)
    except subprocess.TimeoutExpired:
        subprocess.run(["taskkill", "/PID", str(process.pid), "/T", "/F"],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        stdout, _ = process.communicate(timeout=30)
        harness_exit = 124
    log = stdout.decode("utf-8", errors="replace")
    (results / (module + ".log")).write_bytes(stdout)
    reports = re.findall(
        r"(?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms|required no axioms)",
        log, re.DOTALL)
    used = {entry.strip() for group in reports
            for entry in group.split(",") if entry.strip()}
    approved = {"propext", "Classical.choice", "Quot.sound"}
    identities = re.findall(
        r"'([^']+)'\s+(?:depends on axioms:|does not depend on any axioms|required no axioms)",
        log)
    identity_matches = {name: [actual for actual in identities
                              if actual == name or actual.endswith("." + name)]
                        for name in row["audit_names"]}
    exact_identities = (len(identities) == expected_audits and
                        all(len(matches) == 1 for matches in identity_matches.values()))
    accepted = (process.returncode == 0 and harness_exit is None and
                len(reports) == expected_audits and used <= approved and exact_identities)
    receipt = {"module": module, "source_commit": source_commit,
               "git_blob": blob, "sha256": expected_sha, "command": command,
               "lean_version": version,
               "formal_conjectures_commit": "9097e2f90e66d2f6244209cb1c07f7120d17ec53",
               "mathlib_commit": "0df444a360eaa60ab8c11dca51a86af692955474",
               "native_exit": process.returncode, "harness_exit": harness_exit,
               "seconds": round(time.monotonic() - started, 3),
               "stdout": log, "expected_audits": expected_audits, "observed_audits": len(reports),
               "used_axioms": sorted(used), "audit_identity_matches": identity_matches,
               "accepted": accepted}
    if accepted:
        compiled = results / "compiled"
        compiled.mkdir(exist_ok=True)
        files = []
        for file in sorted((formal / output.parent).glob(module + ".*")):
            if file.is_file():
                copied = compiled / file.name
                copied.write_bytes(file.read_bytes())
                files.append({"name": copied.name, "bytes": copied.stat().st_size,
                              "sha256": hashlib.sha256(copied.read_bytes()).hexdigest()})
        assert any(entry["name"] == module + ".olean" for entry in files)
        receipt["compiled_files"] = files
    (results / (module + ".receipt.json")).write_text(
        json.dumps(receipt, indent=2), encoding="utf-8")
    print(json.dumps(receipt, indent=2), flush=True)
    if not accepted:
        failures.append(module)

summary = {"source_commit": source_commit, "modules": len(modules),
           "expected_audits": sum(row["expected_audits"] for row in modules),
           "failed_modules": failures, "accepted": not failures}
(results / "summary.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
print(json.dumps(summary, indent=2), flush=True)
if failures:
    raise SystemExit(1)

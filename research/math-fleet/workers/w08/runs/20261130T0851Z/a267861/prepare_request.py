from pathlib import Path
import hashlib,importlib.util,json
R=Path(__file__).resolve().parent.parent
P=R/'a267861_publication'
identity=json.loads((P/'PROOF_SOURCE_IDENTITY.json').read_text())
proof=(R/'a267861_finite/proof.lean').read_bytes()
assert hashlib.sha256(proof).hexdigest()==identity['sha256']
ref=R/'a343387_verification/reference/verify.py'
assert hashlib.sha256(ref.read_bytes()).hexdigest()=='dc5fc0993d8c14ca58102f4202ea66a728d58436cc58730fa5a1b44be3d5772c'
spec=importlib.util.spec_from_file_location('frozen_schema',ref);v=importlib.util.module_from_spec(spec);spec.loader.exec_module(v)
v.PINS['checker_repository']='tharunekam/open-math-agents'
request={**v.PINS,'schema_version':1,'purpose':'proof_verification','request_id':'w08-a267861-finite-'+identity['proof_source_commit'],'target_id':'oeis-a267861.R1.H1','source_repository':'tharunekam/open-math-agents','source_commit':identity['proof_source_commit'],'proof_path':identity['path'],'proof_git_blob':v.blob_id(proof),'proof_sha256':identity['sha256']}
raw=(json.dumps(request,indent=2,sort_keys=True)+'\n').encode()
v.validate_request(raw)
(P/'request.json').write_bytes(raw)
report={'validated_by_frozen_original_validator':True,'target':'oeis-a267861.R1.H1','proof_source_commit_S':identity['proof_source_commit'],'request_sha256':hashlib.sha256(raw).hexdigest(),'request_git_blob':v.blob_id(raw),'verification_key':v.verification_key(request),'runtime_check_performed':False}
(P/'REQUEST_SCHEMA_VALIDATION.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))


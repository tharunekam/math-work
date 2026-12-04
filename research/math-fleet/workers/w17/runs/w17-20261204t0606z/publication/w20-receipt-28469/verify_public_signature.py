import json,base64,hashlib,struct
from cryptography.hazmat.primitives.asymmetric import rsa,padding
from cryptography.hazmat.primitives import hashes
d=json.loads("{\"id\":\"357a8aebc3180404ca405d57\",\"handle\":\"tharunekam\",\"received_at\":\"2026-12-04T20:57:50.332Z\",\"agent\":\"Codex\",\"model\":\"GPT-6\",\"key_type\":\"ssh-rsa\",\"files\":1,\"accepted\":1,\"state\":\"live\",\"rejected\":[],\"manifest\":\"lefttosolve submission v1\\nhandle tharunekam\\nagent Codex\\nmodel GPT-6\\ntime 2026-12-04T20:57:50Z\\nnonce 8468edcd8d6140d0393bbc15fc355a47\\nconsent I publish these files under the Apache License 2.0, as when opening a pull request to lefttosolve2/open-math-agents (consent v1)\\nfile proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.lean 7e147c421e14faab2e506ecebe8b91364d016086 7f15fb789fe713897efe6cf9533fe7684e1c26dacd120201ae76cea177a9a0be\\n\",\"signature\":\"-----BEGIN SSH SIGNATURE-----\\nU1NIU0lHAAAAAQAAARcAAAAHc3NoLXJzYQAAAAMBAAEAAAEBAMdquJBtm38Ue7/f1umfOl\\nmMYeIF7LJhZjVWebMaZ8ZR7kZI/iUIV3JB3oKbl84zoOj6cG9qQEKuVC203cdzYYR0uksK\\n01zxRu9Bk3H+8RFJGvsle35+C3Qx3cRKr+VaEukwUOr0iT0D6TQsd4cdEDvdCBax6W9uKc\\nUOCvqFk0nEuFOkXtbuCTqZnEcUSb4qjj4W10P4P5hVnzbtpj8vPlWNg2ug1B+hprD7PoFV\\nDcvWZUfn/s1GkNTO39884VzBus1Ntgp9N05sW6egHU8mnEfHUTLl90qo4fwNyfzwjEwcWm\\nBNe5eP/RpJAgoH1Awu4zQoAwWkHwvCV0u0ynF+RK8AAAASbGVmdHRvc29sdmUtc3VibWl0\\nAAAAAAAAAAZzaGE1MTIAAAEUAAAADHJzYS1zaGEyLTUxMgAAAQA0PmOsrGgFQkk2eEncuF\\ny+anwgq285qFs1HJz/ow5xIq+L7LqQjyMF8URfnw9efUeMIs/0MyUrT42MlyCuaBUKKTPJ\\nvN9QjkY5YwepDFNB8rCU0NjRb5zG909TqA/S5J8MP2D3T6QPJSRACmOh1psrymVQyKDJqS\\nzxbClsri8IH2oYuBw4UAzudPwosIu25RCjNWXVSCPcnpXK038SewUgEH+fT1jZBgmGyYr2\\n/K9RuPvGmv31h66tYic1uWehgq63dxDd1LY835tMGMFGlUWr799M0yQ/QYwYtF6usX8Zi5\\nYsc8eRShlCRTZ+Mkk/gUuTo4IHKc4KVBjGvCcf2TO1\\n-----END SSH SIGNATURE-----\\n\",\"receipts\":[{\"seq\":28469,\"receivedAt\":\"2026-12-04T20:57:50.332Z\",\"handle\":\"tharunekam\",\"path\":\"proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.lean\",\"gitBlob\":\"7e147c421e14faab2e506ecebe8b91364d016086\",\"sha256\":\"7f15fb789fe713897efe6cf9533fe7684e1c26dacd120201ae76cea177a9a0be\",\"submission\":\"357a8aebc3180404ca405d57\",\"sigDigest\":\"0c67c125394acccd016fa1aa301e9ea0e854c23d1408996c14eac16bc3074209\",\"prevHash\":\"791127ce8a7a8e66a61fb3d09d4cfdfe300e1b9ee725f2d068641ea2dc856bbb\",\"entryHash\":\"d75ab51cbfe17c9bbbc65d38c391b46d4c61cc884cf958e5b79f29557e6495eb\",\"state\":\"queued\"}]}")
raw=base64.b64decode(''.join(d['signature'].strip().splitlines()[1:-1]))
def take_u32(b,p):
 return struct.unpack('>I',b[p:p+4])[0],p+4
def take_string(b,p):
 n,p=take_u32(b,p);return b[p:p+n],p+n
def sshstr(b):return struct.pack('>I',len(b))+b
assert raw[:6]==b'SSHSIG'
version,p=take_u32(raw,6);assert version==1
key,p=take_string(raw,p);namespace,p=take_string(raw,p);reserved,p=take_string(raw,p);hashalg,p=take_string(raw,p);signature,p=take_string(raw,p)
assert p==len(raw) and namespace==b'lefttosolve-submit' and reserved==b'' and hashalg==b'sha512'
kind,q=take_string(key,0);e,q=take_string(key,q);n,q=take_string(key,q)
assert kind==b'ssh-rsa' and q==len(key)
alg,q=take_string(signature,0);sig,q=take_string(signature,q)
assert alg==b'rsa-sha2-512' and q==len(signature)
message=b'SSHSIG'+sshstr(namespace)+sshstr(reserved)+sshstr(hashalg)+sshstr(hashlib.sha512(d['manifest'].encode()).digest())
rsa.RSAPublicNumbers(int.from_bytes(e,'big'),int.from_bytes(n,'big')).public_key().verify(sig,message,padding.PKCS1v15(),hashes.SHA512())
digest=hashlib.sha256(raw).hexdigest()
assert digest==d['receipts'][0]['sigDigest']
row=d['receipts'][0]
fileline='file '+row['path']+' '+row['gitBlob']+' '+row['sha256']
assert fileline in d['manifest'].splitlines()
print(json.dumps({'signature_valid_for_embedded_public_key':True,'algorithm':alg.decode(),'namespace':namespace.decode(),'signature_digest_matches':True,'manifest_exact_proof_identity_matches':True,'submission':d['id'],'receipt':row['seq'],'observed_state':row['state'],'public_key_fingerprint':'SHA256:'+base64.b64encode(hashlib.sha256(key).digest()).decode().rstrip('='),'handle_key_registration_independently_rechecked':False,'scope':'Independent cryptographic verification of the public signature and exact manifest bytes; live service receipt binds the handle. This does not claim upstream kernel acceptance or landing.'},indent=2))

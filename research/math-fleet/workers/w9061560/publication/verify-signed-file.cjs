"use strict";
// OpenSSH PROTOCOL.sshsig, RFC 8332 section 3, and RFC 8017 section 9.2.
function verifySignedFile(obj,expected,env){
  const {base64,utf8,encode,sha256,sha512}=env;
  function ok(p,s){if(!p)throw Error(s);}
  const hex=b=>Array.from(b,x=>x.toString(16).padStart(2,"0")).join("");
  const unhex=h=>Uint8Array.from(h.match(/../g)||[],v=>parseInt(v,16));
  const big=a=>a.reduce((x,y)=>(x<<8n)|BigInt(y),0n);
  const concat=(...arr)=>{const out=new Uint8Array(arr.reduce((n,a)=>n+a.length,0));let i=0;for(const v of arr){out.set(v,i);i+=v.length;}return out;};
  const field=b=>concat(Uint8Array.of(b.length>>>24,(b.length>>>16)&255,(b.length>>>8)&255,b.length&255),b);
  function reader(bytes){
    let i=0;
    function get(n){ok(n>=0&&i+n<=bytes.length,"Truncated signature field");const r=bytes.slice(i,i+n);i+=n;return r;}
    function uint(){return Number(big(get(4)));}
    return {get,uint,field:()=>get(uint()),end:()=>ok(i===bytes.length,"Trailing signature bytes")};
  }
  const delimiters=/^-----BEGIN SSH SIGNATURE-----\r?\n([A-Za-z0-9+/=\r\n]+)\r?\n-----END SSH SIGNATURE-----(?:\r?\n)?$/;
  const armor=delimiters.exec(obj.signature||"");ok(armor,"Malformed detached SSH signature");
  const sigBytes=base64(armor[1].replace(/\s/g,"")),msg=reader(sigBytes);ok(utf8(msg.get(6))==="SSHSIG"&&msg.uint()===1,"Unknown SSH signature version");
  const key=msg.field(),scope=msg.field(),reserved=msg.field(),hashName=msg.field(),signature=msg.field();msg.end();
  ok(utf8(scope)==="lefttosolve-submit"&&reserved.length===0&&utf8(hashName)==="sha512","Unexpected namespace, reserved field or hash algorithm");
  const kr=reader(key);ok(utf8(kr.field())==="ssh-rsa","Unexpected public key encoding");
  function mpint(bytes){ok(bytes.length>0&&(bytes[0]&128)===0&&(bytes.length===1||bytes[0]!==0||(bytes[1]&128)!==0),"Noncanonical public integer");return big(bytes);}
  const exponent=mpint(kr.field()),modulus=mpint(kr.field());kr.end();
  const keyDigest=sha256(key),expectedFingerprint="BPZ5tShDqMW9LvLWz0IW851Kb0ov3jOdU8JFh5Et+Mc";
  ok(keyDigest===hex(base64(expectedFingerprint+"=")),"Signature key differs from previously independently verified @tharunekam key");
  ok(exponent===65537n&&modulus>0n,"Unexpected original public exponent");
  const sr=reader(signature);ok(utf8(sr.field())==="rsa-sha2-512","Unexpected signature algorithm");const raw=sr.field();sr.end();
  const sig=big(raw),octets=Math.ceil(modulus.toString(2).length/8);
  ok(raw.length===octets&&sig>0n&&sig<modulus,"Out-of-range RSA signature");
  const signed=concat(encode("SSHSIG"),field(scope),field(reserved),field(hashName),field(sha512(encode(obj.manifest))));
  const digestInfo=concat(unhex("3051300d060960864801650304020305000440"),sha512(signed));
  const ps=octets-digestInfo.length-3;ok(ps>=8,"Short PKCS1 padding");
  const encoded=concat(Uint8Array.of(0,1),new Uint8Array(ps).fill(255),Uint8Array.of(0),digestInfo);
  let power=exponent,x=sig,y=1n;while(power>0n){if(power&1n)y=y*x%modulus;x=x*x%modulus;power>>=1n;}
  ok(y===big(encoded),"Full-length RSA SHA-512 signature mismatch");
  ok(obj.handle==="tharunekam"&&obj.key_type==="ssh-rsa"&&/^[a-f\d]{24}$/.test(obj.id),"Wrong signed submission identity");
  const lines=obj.manifest.split("\n");ok(lines.at(-1)===""&&lines[0]==="lefttosolve submission v1"&&lines[1]==="handle tharunekam","Wrong manifest header");
  const entries=new Map();for(const l of lines.filter(s=>s.startsWith("file "))){
    const m=/^file (\S+) ([0-9a-f]{40}) ([0-9a-f]{64})$/.exec(l);
    ok(m&&!entries.has(m[1]),"Duplicate or malformed signed file");entries.set(m[1],{blob:m[2],sha:m[3]});
  }
  const sigDigest=sha256(sigBytes);
  ok(Array.isArray(obj.receipts)&&new Set(obj.receipts.map(s=>s.path)).size===obj.receipts.length,"Duplicate original receipt");
  for(const r of obj.receipts){const q=entries.get(r.path);ok(Number.isSafeInteger(r.seq)&&r.seq>0&&typeof r.state==="string"&&/^[a-f0-9]{64}$/.test(r.entryHash)&&q&&r.submission===obj.id&&r.handle===obj.handle&&r.sigDigest===sigDigest&&r.gitBlob===q.blob&&r.sha256===q.sha,"Receipt does not match signed manifest");
    const line=["r1",r.seq,r.receivedAt,r.handle,r.path,r.gitBlob,r.sha256,r.submission,r.sigDigest,r.prevHash].join(" ");
    ok(/^[a-f0-9]{64}$/.test(r.prevHash)&&sha256(encode(line))===r.entryHash,"Hash-chained journal entry mismatch");}
  const wanted=entries.get(expected.path),r=obj.receipts.find(v=>v.path===expected.path);
  ok(wanted&&wanted.blob===expected.blob&&wanted.sha===expected.sha256&&r,"Claimed file absent or differs in the signed record");
  return {submission:obj.id,handle:obj.handle,received_at:obj.received_at,file:r.path,git_blob:r.gitBlob,sha256:r.sha256,seq:r.seq,state:r.state,signature_sha256:sigDigest,namespace:utf8(scope),fingerprint:"SHA256:"+expectedFingerprint,public_key_sha256:keyDigest,signature_algorithm:"rsa-sha2-512",all_manifest_files:entries.size,all_bound_receipts:obj.receipts.length};
}
if(require.main===module){
  const fs=require("node:fs"),crypto=require("node:crypto");
  const [file,path,blob,sha256]=process.argv.slice(2);
  if(!file||!path||!blob||!sha256)throw Error("Pass signed response JSON, target path, Git blob, and SHA-256");
  const env={base64:s=>Buffer.from(s,"base64"),utf8:b=>Buffer.from(b).toString("utf8"),encode:s=>Buffer.from(s,"utf8"),sha256:b=>crypto.createHash("sha256").update(b).digest("hex"),sha512:b=>crypto.createHash("sha512").update(b).digest()};
  console.log(JSON.stringify(verifySignedFile(JSON.parse(fs.readFileSync(file,"utf8")),{path,blob,sha256},env),null,2));
}
module.exports=verifySignedFile;

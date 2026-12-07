function verify(data,record,sha256) {
  const n=data.cutoff,flags=new Uint8Array(n+1);
  for(let i=2;i*i<=n;i++)if(!flags[i])for(let j=i*i;j<=n;j+=i)flags[j]=1;
  const allowed=[];
  for(let i=2;i<=n;i++)if(!flags[i]&&(i%5===2||i%5===3))allowed.push(i);
  if(allowed.length!==data.rows.length||data.rows.some(([p,r],i)=>p!==allowed[i]||r<0||r>=p))
    throw Error('prime support or residue out of range');
  const origin=BigInt(record.origin_hex);
  if(data.hi-data.lo+1!==data.sites)throw Error('bad source interval length');
  const own=new Uint32Array(data.sites);
  let modulus=1n;
  for(const [p,r] of data.rows){
    const q=BigInt(p);modulus*=q;
    if(Number(origin%q)!==((data.lo-r)%p+p)%p)throw Error('CRT residue mismatch');
    let start=(r-data.lo)%p; if(start<0)start+=p;
    for(let j=start;j<own.length;j+=p)if(!own[j])own[j]=p;
  }
  if(origin<0||origin>=modulus||origin.toString(2).length!==record.origin_bits||
     modulus.toString(2).length!==record.modulus_bits)throw Error('origin bounds mismatch');
  const packed=new Uint8Array(4*own.length);
  for(let j=0;j<own.length;j++){
    const p=own[j];
    if(!p||(origin+BigInt(j))%BigInt(p)!==0n)throw Error('uncovered index '+j);
    for(let k=0;k<4;k++)packed[4*j+k]=(p>>>(8*k))&255;
  }
  const witness=sha256(packed);
  if(witness!==record.witness_le32_sha256)throw Error('least witness digest mismatch');
  return {cutoff:n,rows:allowed.length,sites:own.length,all_origin_plus_index_divisibilities:true,
          origin_bits:origin.toString(2).length,modulus_bits:modulus.toString(2).length,
          witness_le32_sha256:witness};
}

const {readFileSync}=require("node:fs");
const {createHash}=require("node:crypto");
const [rowFile,originFile]=process.argv.slice(2);
const result=verify(JSON.parse(readFileSync(rowFile,"utf8")),JSON.parse(readFileSync(originFile,"utf8")),bytes=>createHash("sha256").update(bytes).digest("hex"));
process.stdout.write(JSON.stringify(result,null,2)+"\n");

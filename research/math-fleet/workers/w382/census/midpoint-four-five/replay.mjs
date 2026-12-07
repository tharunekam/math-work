import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
function maskedTwenty() {
  const table=new Uint8Array(1<<20);
  const populations=new Uint8Array(1<<20);
  for(let m=1;m<table.length;m++){
    populations[m]=populations[m>>1]+(m&1);
    let start=0,step=0;
    for(let d=1;3*d<20;d++){
      const ends=m&(m>>>d)&(m>>>(2*d))&(m>>>(3*d));
      if(ends){start=ends&-ends;step=d;break;}
    }
    if(!start){table[m]=populations[m];continue;}
    table[m]=Math.max(...[0,1,2,3].map(i=>table[m^(start<<(i*step))]));
  }
  return table;
}
function prepareRight(table) {
  const flags=Array.from({length:46},(_,j)=>1n<<BigInt(j));
  const low=flags.map(x=>x-1n), masks=[];
  const fixed=[], same=Array.from({length:45},()=>[]);
  for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
    const sites=[a,a+d,a+2*d,a+3*d];
    if(sites[3]<45)continue;
    const left=sites.filter(i=>i<45).reduce((m,i)=>m|flags[i],0n);
    const right=sites.filter(i=>i>=45).map(i=>i-45);
    const last=right.at(-1),pivot=right.at(-2),earlier=right.slice(0,-2).reduce((m,i)=>m|flags[i],0n);
    const row={left,pivot,earlier,drop:flags[last]};
    if(!left)same[pivot].push(row);
    else fixed.push(row);
  }
  function score(n,available) {
    if(n<=20)return table[Number(available)];
    let a=table[Number(available&low[20])], b=table[Number(available>>BigInt(n-20))];
    if(n<=40)return Math.min(a+table[Number(available>>20n)],b+table[Number(available&low[n-20])]);
    a+=table[Number((available>>20n)&low[20])]+table[Number(available>>40n)];
    b+=table[Number(available&low[n-40])]+table[Number((available>>BigInt(n-40))&low[20])];
    return Math.min(a,b);
  }
  return function verify(leftWord,minimum=20,requiredTwelve=null) {
    let blocked=0n;
    const active=same.map(rows=>rows.slice());
    for(const row of fixed)if((leftWord&row.left)===row.left){
      if(row.pivot===undefined)blocked|=row.drop;
      else active[row.pivot].push(row);
    }
    let nodes=0;
    const words=[];
    function search(j,on,ban,count) {
      nodes++;
      const n=45-j;
      if(count+score(n,(ban>>BigInt(j))^low[n])<minimum)return;
      if(n===0){words.push([String(on),count]);return;}
      search(j+1,on,ban,count);
      if(!(ban&flags[j])){
        let projected=ban;
        for(const r of active[j])if((on&r.earlier)===r.earlier)projected|=r.drop;
        search(j+1,on|flags[j],projected,count+1);
      }
    }
    if(requiredTwelve===null)search(0,0n,blocked,0);
    else {
      let w=0n,b=blocked,k=0;
      for(let j=0;j<12;j++) if(BigInt(requiredTwelve)&flags[j]) {
        if(b&flags[j]) throw Error("Incompatible fixed physical pair");
        for(const r of active[j])if((w&r.earlier)===r.earlier)b|=r.drop;
        w|=flags[j];k++;
      }
      search(12,w,b,k);
    }
    return {nodes,words};
  }
}
function reverse45(w){let r=0n;for(let j=0n;j<45n;j++)if(w&(1n<<j))r|=1n<<(44n-j);return r;}

function sha256Bytes(bytes) {
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const len=bytes.length;const m=new Uint8Array(Math.ceil((len+9)/64)*64);m.set(bytes);m[len]=128;
 const dv=new DataView(m.buffer);dv.setUint32(m.length-8,Math.floor(len/0x20000000));dv.setUint32(m.length-4,(len*8)>>>0);
 const w=new Uint32Array(64);const ro=(a,n)=>(a>>>n)|(a<<(32-n));
 for(let pos=0;pos<m.length;pos+=64){
  for(let i=0;i<16;i++)w[i]=dv.getUint32(pos+4*i);
  for(let i=16;i<64;i++){let x=w[i-15],y=w[i-2];w[i]=w[i-16]+(ro(x,7)^ro(x,18)^(x>>>3))+w[i-7]+(ro(y,17)^ro(y,19)^(y>>>10))}
  let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(ro(e,6)^ro(e,11)^ro(e,25))+((e&f)^(~e&g))+k[i]+w[i])>>>0;const t2=((ro(a,2)^ro(a,13)^ro(a,22))+((a&b)^(a&c)^(b&c)))>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0}
  [a,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)>>>0);
 }
 return H.map(x=>x.toString(16).padStart(8,'0')).join('')
}
function lowMidpointClasses(k,start,stop,provided) {
 const solve=provided??prepareRight(maskedTwenty()), records=[];
 const pop=w=>w.toString(2).split('1').length-1;
 const patterns=Array.from({length:4096},(_,i)=>i).filter(i=>pop(i)===k&&[1,2,3].every(d=>!(i&(i>>d)&(i>>(2*d))&(i>>(3*d)))));
 const utf8=x=>Uint8Array.from(x,c=>c.charCodeAt(0));
 for(const p of patterns.slice(start,stop)){
  const first=solve(0n,21,p);let partnerNodes=0, comparisons=0;
  const rank={},exceptions=[];
  for(const [r,n] of first.words){const other=solve(reverse45(BigInt(r)),20);partnerNodes+=other.nodes;comparisons+=other.words.length;rank[n]=(rank[n]??0)+1;
    for(const [w,c]of other.words){const left=reverse45(BigInt(w));const board=left|(BigInt(r)<<45n);
     if(pop(board)!==n+c)throw Error('population');for(let d=1n;3n*d<90n;d++)if(board&(board>>d)&(board>>(2n*d))&(board>>(3n*d)))throw Error('invalid board');
     exceptions.push({right:r,left:String(left),size:n+c,board:String(board)})}}
  records.push({pattern:p,selector_nodes:first.nodes,selector_sha256:sha256Bytes(utf8(JSON.stringify(first.words))),selector_count:first.words.length,rank,partner_nodes:partnerNodes,partner_count:comparisons,boards:exceptions})
 }
 return {initial_population:k,start,stop:Math.min(stop,patterns.length),patterns:patterns.length,records}
}

export {prepareRight, maskedTwenty, reverse45};
import {fileURLToPath} from 'node:url';
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const p=JSON.parse(readFileSync(process.argv[2],'utf8'));
  assert.deepEqual(lowMidpointClasses(p.initial_population,p.start,p.stop),p);
  console.log(JSON.stringify({k:p.initial_population,start:p.start,stop:p.stop,patterns:p.records.length}));
}

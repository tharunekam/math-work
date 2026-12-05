import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
export function independentBentFaces(start,stop) {
 const P=8388608,table=Array.from({length:19683},(_,n)=>Uint8Array.from({length:9},(_,k)=>Math.floor(n/3**k)%3));
 const faceRows=Array.from({length:9},(_,a)=>Int8Array.from({length:9},(_,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3)));
 const keys=[],groups=new Map(),first=[],second=[];
 function key8(a){let n=0;for(const v of a)n=n*10+v;return n;}
 for(let n=0;n<table.length;n++){
  const v=table[n],key=[];for(const h of [2,6,8,7]){let zero=0,two=0;for(let j=0;j<9;j++){const c=(3+v[faceRows[h][j]]-v[j])%3;zero+=Number(c===0);two+=Number(c===2);}key.push(zero,two);}
  keys.push(key);const keynum=key8(key);if(!groups.has(keynum))groups.set(keynum,[]);groups.get(keynum).push(n);
  if(v[0]===0){second.push(n);if(v[1]===0&&v[3]===0)first.push(n);}
 }
 if(first.length!==729||second.length!==6561||start<0||stop>729||start>=stop)throw Error('Invalid range');
 const out=[],active=Array.from({length:27},(_,i)=>i).filter(x=>![0,1,3,9].includes(x));let passedH=0,pairs=0;
 for(let ib=start;ib<stop;ib++){const n0=first[ib],a=table[n0];
  for(const n1 of second){pairs++;const b=table[n1],k=[];let ok=true;for(let j=0;j<8;j++){
    const v=9-keys[n0][j]-keys[n1][j];if(v<0){ok=false;break;}k.push(v);
   }if(!ok)continue;const ks=groups.get(key8(k));if(!ks)continue;passedH+=ks.length;
   const zero=new Int8Array(9),two=new Int8Array(9);
   for(let e=0;e<9;e++)for(let x=0;x<9;x++){const v=(3+b[faceRows[e][x]]-a[x])%3;zero[e]+=Number(v===0);two[e]+=Number(v===2);}
   for(const n2 of ks){const c=table[n2];let pass=true;
    for(let e=8;e>=0&&pass;e--){let z=zero[e],t=two[e];const add=faceRows[e];for(let x=0;x<9;x++){
      const d1=(3+c[add[x]]-b[x])%3,d2=(3+a[add[x]]-c[x])%3;z+=Number(!d1)+Number(!d2);t+=Number(d1===2)+Number(d2===2);
     }if(z!==9||t!==9)pass=false;
    }
    if(pass){let low=0,hi=0;for(let j=0;j<active.length;j++){const v=active[j],val=v<9?a[v]:v<18?b[v-9]:c[v-18];if(val===1)low|=1<<j;else if(val===2)hi|=1<<j;}out.push(low+P*hi);}
   }
  }
 }
 return {start,stop,face_pairs:pairs,after_horizontal:passedH,normalized_codes:out.sort((a,b)=>a-b)};
}
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){const [start,stop,bin,out]=process.argv.slice(2);if(!out)throw Error('Expected START STOP FULL_CODE_BIN OUTPUT');const r=independentBentFaces(Number(start),Number(stop)),b=readFileSync(bin),K=new Set();for(let i=0;i<b.length;i+=6)K.add(b.readUIntLE(i,6));const a=Buffer.alloc(6*r.normalized_codes.length);r.normalized_codes.forEach((v,i)=>{if(!K.has(v))throw Error('Missing independently recovered scalar');a.writeUIntLE(v,6*i,6);});r.scalar_count=r.normalized_codes.length;r.scalar_sha256=createHash('sha256').update(a).digest('hex');delete r.normalized_codes;writeFileSync(out,JSON.stringify(r)+'\n');}

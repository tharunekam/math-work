function scanAuxiliary(n,lo,hi,maxDegree){
 const out={},simple=new Uint8Array(Math.floor(Math.sqrt(hi))+2),ps=[];for(let q=2;q<simple.length;q++)if(!simple[q]){ps.push(q);for(let j=q*q;j<simple.length;j+=q)simple[j]=1;}
 let examined=0;for(let start=lo;start<=hi;start+=500000){const end=Math.min(hi,start+499999),s=new Uint8Array(end-start+1);
  for(const q of ps){const a=Math.max(q*q,Math.ceil(start/q)*q);for(let j=a;j<=end;j+=q)s[j-start]=1;}
  for(let ix=0;ix<s.length;ix++)if(!s[ix]){const p=start+ix;if(p<2)continue;examined++;const residue=Number(n%BigInt(p)),high=Math.floor(residue/16384),low=residue%16384;let v=1;
   for(let d=1;d<=maxDegree;d++){v=p<94906264?v*residue%p:(((v*high)%p)*16384+v*low)%p;if(v===1){if(p>d+1)(out[d]??=[]).push(p);break;}}
  }
 }
 return {lo,hi,maxDegree,examined,primes_of_order:out};
}
module.exports={scanAuxiliary};

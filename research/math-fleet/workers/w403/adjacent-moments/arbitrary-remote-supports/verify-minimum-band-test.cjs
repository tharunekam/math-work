'use strict';
function rise(d,k){let p=1n;for(let i=0;i<k;i++)p*=BigInt(d+i);return p;}
function rows(d,marks,D){
 const coefficients=[];
 function rec(i,v,e,n){if(i===marks.length){coefficients[v]=(coefficients[v]||0n)+rise(d,n)*(1n<<BigInt(D+e));return;}
  rec(i+1,v,e,n);rec(i+1,v+marks[i][0],e+marks[i][1],n+1);}
 rec(0,0,0,0);return Array.from({length:coefficients.length},(_,i)=>coefficients[i]||0n);
}
function direct(d,marks,H){
 const e=[1n];for(const [v,a] of marks){const shift=H*v+a;if(shift<1)throw Error('nonpositive exponent');
  const w=1n<<BigInt(shift);e.push(0n);for(let k=e.length-1;k;k--)e[k]+=w*e[k-1];}
 return e.reduce((z,x,k)=>z+rise(d,k)*x,0n);
}
function audit(){
 let seed=8197;function next(n){seed=(Math.imul(seed,1103515245)+12345)>>>0;return(seed>>>6)%n;}
 const out={numericalPairs:0,signedOffsetPairs:0,ordinaryDigits:0,exceptionalDigits:0,unequal:0,largestNumberOfMovingBands:0,maximumH:0};
 function make(n,wide,adjacent){const got=adjacent?[[5,1],[5,2]]:[],keys=new Set(got.map(x=>x.join(',')));
  while(got.length<n){const v=wide?next(13):4+next(3),e=v===0?1+next(4):next(8)-3,key=v+','+e;if(keys.has(key))continue;keys.add(key);got.push([v,e]);}return got;}
 for(let i=0;i<240;i++){
  const S=make(5+2*next(4),i%2===0,false),T=make(5+2*next(4),i%2===0,true);
  const loss=marks=>marks.reduce((z,[,e])=>z+Math.max(-e,0),0),D=Math.max(loss(S),loss(T));
  const C=rows(1,S,D),F=rows(3,T,D),sum=r=>r.reduce((z,x)=>z+x,0n);
  const B=sum(C)>sum(F)?sum(C):sum(F),H=B.toString(2).length,mask=(1n<<BigInt(H))-1n;
  for(const [d,marks,r,key] of [[1,S,C,'ordinaryDigits'],[3,T,F,'exceptionalDigits']]){
   let total=direct(d,marks,H)<<BigInt(D);
   for(const x of r){if((total&mask)!==x)throw Error('digit mismatch');total>>=BigInt(H);out[key]++;}
   if(total!==0n)throw Error('extra digit');
  }
  if(direct(1,S,H)===direct(3,T,H))throw Error('unexpected equality');
  out.numericalPairs++;out.unequal++;if(D>0)out.signedOffsetPairs++;out.maximumH=Math.max(out.maximumH,H);
  out.largestNumberOfMovingBands=Math.max(out.largestNumberOfMovingBands,new Set([...S,...T].map(x=>x[0]).filter(x=>x>0)).size);
 }
 return out;
}
module.exports={audit};if(require.main===module)console.log(JSON.stringify(audit(),null,2));

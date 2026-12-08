const replay = function replay(){
 let stats={fields:[],weighted_checks:0,failures:0};
 function assert(ok){if(!ok){stats.failures++;throw Error("assertion failed")}}
 for(const mod of [[0,1],[1,0,1],[1,2,0,1],[2,1,0,0,1]]){
  const d=mod.length-1,q=3**d;
  const digits=x=>Array.from({length:d},(_,i)=>Math.floor(x/3**i)%3);
  const enc=a=>a.reduce((s,x,i)=>s+((x%3+3)%3)*3**i,0);
  const sub=(x,y)=>enc(digits(x).map((v,i)=>v-digits(y)[i]));
  const mul=(x,y)=>{let a=digits(x),b=digits(y),z=Array(2*d-1).fill(0);for(let i=0;i<d;i++)for(let j=0;j<d;j++)z[i+j]+=a[i]*b[j];for(let k=z.length-1;k>=d;k--){let v=((z[k]%3)+3)%3;for(let j=0;j<d;j++)z[k-d+j]-=v*mod[j]}return enc(z.slice(0,d))};
  for(let x=1;x<q;x++)assert(Array.from({length:q-1},(_,i)=>i+1).some(y=>mul(x,y)===1));
  const n=(p,r)=>mul(sub(p[0],r[0]),sub(p[1],r[1]));const allowed=x=>x===0||x===1;
  const a=[0,0],b=[1,1],c=[0,1],e=[1,0],m=[2,2];const eq=(x,y)=>x[0]===y[0]&&x[1]===y[1];
  let supports=[],corners=[],tests=0;
  for(let x=0;x<q;x++)for(let y=0;y<q;y++){let p=[x,y];tests++;if(allowed(n(p,a))&&allowed(n(p,b))){assert([a,b,c,e,m].some(r=>eq(p,r)));supports.push(p);if(allowed(n(p,c))){assert([a,b,c].some(r=>eq(p,r)));corners.push(p)}}}
  assert(supports.length===5&&corners.length===3);
  let supportChecks=0,rankTwo=0;
  for(let mask=0;mask<32;mask++){let s=supports.filter((_,i)=>mask>>i&1);if(!s.some(p=>eq(p,a))||!s.some(p=>eq(p,b)))continue;supportChecks++;if(!s.every(p=>s.every(r=>allowed(n(p,r)))))continue;
    if(s.some(p=>p[0]!==p[1])){rankTwo++;assert(s.length===3);assert(s.some(p=>eq(p,c))!==s.some(p=>eq(p,e)));assert(s.flatMap((p,i)=>s.slice(i+1).map(r=>n(p,r))).filter(x=>x===1).length===1)}
  }
  assert(rankTwo===2);stats.fields.push({q,pair_tests:tests,support_checks:supportChecks,rank_two_supports:rankTwo});
 }
 for(let a=1;a<=64;a++)for(let b=1;b<=64;b++)for(let c=1;c<=64;c++){let H=Math.max(a+c,b+c);assert(a+b+c+1<=2*H);assert(2*H-(a+b+c)===Math.abs(a-b)+c);stats.weighted_checks++}
 return stats;
};
console.log(JSON.stringify(replay(),null,2));

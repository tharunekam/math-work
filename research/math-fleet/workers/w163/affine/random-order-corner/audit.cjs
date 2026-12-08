"use strict";
function audit(){
  function ok(b,msg){if(!b)throw Error(msg)}
  function rank(rows){const B=new Map();for(let r of rows){while(r){const k=r.toString(2).length-1;if(B.has(k))r^=B.get(k);else{B.set(k,r);break}}}return B.size}
  function parity(x){let p=0;while(x){p^=1;x&=x-1}return p}
  let seed=0x163a7e;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
  function shuffle(n){let a=Array.from({length:n},(_,i)=>i);for(let i=n-1;i>0;i--){let j=rnd(i+1);[a[i],a[j]]=[a[j],a[i]]}return a}
  const counts={shears:0,scalar:0,cyclic:0,cornerRows:0,endpointRows:0,rankBounds:0,orderBounds:0,localIncidence:0,characterChecks:0,generalGraphs:0,highDegreeVertices:0,exactScalar:0};
  function test(q,v,edges,shear,scalar=false){
    const adj=Array.from({length:v},()=>[]),R=[],M=[];
    for(const [s,t,a] of edges){adj[s].push([t,a]);adj[t].push([s,a]);for(let x=0;x<q;x++){let y=x^a;if(x>=y)continue;R.push((1n<<BigInt(s*q+x))^(1n<<BigInt(s*q+y))^(1n<<BigInt(t*q+x))^(1n<<BigInt(t*q+y)));if(shear)M.push((1n<<BigInt(x))^(1n<<BigInt(y))^(1n<<BigInt(q+(x^s)))^(1n<<BigInt(q+(y^s))))}}
    let rr=rank(R),S=0;counts.cornerRows+=R.length;counts.endpointRows+=M.length;
    // Exact rational bound on the loss from the local projection ranks.
    let num=0n,den=1n;function add(a,b){num=num*BigInt(b)+BigInt(a)*den;den*=BigInt(b);let x=num,y=den;while(y){let z=x%y;x=y;y=z}if(x){num/=x;den/=x}}
    for(let s=0;s<v;s++){
      const dirs=adj[s].map(e=>e[1]),h=2**rank(dirs.map(BigInt));S+=q-q/h;
      let zeros=0;const freq=new Map();for(let z=0;z<q;z++){let w=dirs.filter(a=>parity(z&a)).length;freq.set(w,(freq.get(w)||0)+1);if(w) add(1,w+1);else zeros++;counts.characterChecks++}
      ok(zeros===q/h,"annihilator");
      if(shear){ok(new Set(dirs).size===dirs.length&&dirs.length===h-1,"neighbor subspace");if(h>1){ok(freq.size===2&&freq.get(h/2)===q-q/h,"half weight");}if(h>=8)counts.highDegreeVertices++}
    }
    ok(BigInt(S-rr)*den<=num,"random-order bound");counts.rankBounds++;
    if(shear){ok(4*(S-rr)<=q*q,"quadratic coefficient");let m=rank(M);ok(S-rr-m>=0,"negative gluing defect");
      if(scalar){ok(S-rr===q*(q-2)/4,"scalar sharpness");counts.exactScalar++}
    }
    for(let k=0;k<4;k++){
      const perm=shuffle(v),pos=Array(v);perm.forEach((s,i)=>pos[s]=i);let lb=0;
      for(let s=0;s<v;s++){const D=adj[s].filter(([t,a])=>pos[s]<pos[t]).map(([t,a])=>a),h=2**rank(D.map(BigInt));lb+=q-q/h;
        if(q<=16&&k===0){const rows=[];for(const a of D)for(let x=0;x<q;x++)if(x<(x^a))rows.push((1n<<BigInt(x))^(1n<<BigInt(x^a)));ok(rank(rows)===q-q/h,"local rank");counts.localIncidence++}
      }ok(rr>=lb,"triangular rank");counts.orderBounds++;
    }
    // Count cyclic cases without relying on rank formula.
    if(shear){let seen=new Set(),c=0;for(let s=0;s<v;s++)if(!seen.has(s)){c++;let queue=[s];seen.add(s);for(let k=0;k<queue.length;k++)for(const [t] of adj[queue[k]])if(!seen.has(t)){seen.add(t);queue.push(t)}}if(edges.length>v-c)counts.cyclic++}
  }
  const polys={1:3,2:7,3:11,4:19,5:37,6:67};
  for(let d=1;d<=6;d++){
    const q=2**d,p=polys[d];function mul(a,b){let z=0;while(b){if(b&1)z^=a;b>>=1;a<<=1;if(a&q)a^=p}return z}
    function run(basis,scalar){const L=a=>{let y=0;for(let i=0;i<d;i++)if(a&(1<<i))y^=basis[i];return y};let E=[],used=new Set();for(let s=0;s<q;s++)for(let t=s+1;t<q;t++){let a=s^t;if(L(a)===mul(mul(s,t),a)){ok(!used.has(a),"duplicate direction");used.add(a);E.push([s,t,a])}}test(q,q,E,true,scalar);counts.shears++;if(scalar)counts.scalar++}
    if(d<=3){for(let i=0;i<q**d;i++){let n=i,b=[];for(let j=0;j<d;j++){b.push(n%q);n=Math.floor(n/q)}run(b,false)}}
    else{for(let i=0;i<(d===4?120:d===5?32:16);i++){const b=[];for(let j=0;j<d;j++)b.push(rnd(q));run(b,false)}}
    for(let lam=1;lam<q;lam++)run(Array.from({length:d},(_,i)=>mul(lam,1<<i)),true)
  }
  for(let i=0;i<120;i++){let q=16,v=5+rnd(6),E=[];for(let s=0;s<v;s++)for(let t=s+1;t<v;t++)if(rnd(3)===0)E.push([s,t,1+rnd(q-1)]);test(q,v,E,false);counts.generalGraphs++}
  return counts;
}
console.log(JSON.stringify(audit()));

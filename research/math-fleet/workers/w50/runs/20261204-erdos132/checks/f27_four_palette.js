'use strict';
function replay() {
 const q=27,N=q*q,mod=x=>((x%3)+3)%3, digits=x=>[x%3,Math.floor(x/3)%3,Math.floor(x/9)%3], enc=a=>mod(a[0])+3*mod(a[1])+9*mod(a[2]);
 const add=(a,b)=>enc(digits(a).map((x,i)=>x+digits(b)[i]));
 const sub=(a,b)=>enc(digits(a).map((x,i)=>x-digits(b)[i]));
 const mul=(a,b)=>{let u=digits(a),v=digits(b),w=[0,0,0,0,0];for(let i=0;i<3;i++)for(let j=0;j<3;j++)w[i+j]+=u[i]*v[j];for(let i=4;i>=3;i--){w[i-3]+=w[i];w[i-2]+=w[i];}return enc(w);};
 const M=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>mul(a,b))), S=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>sub(a,b))), A=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>add(a,b)));
 const fail=m=>{throw Error(m)};
 let fieldChecks=0;for(let a=0;a<q;a++)for(let b=0;b<q;b++)for(let c=0;c<q;c++){if(M[M[a][b]][c]!==M[a][M[b][c]]||M[a][A[b][c]]!==A[M[a][b]][M[a][c]])fail("field");fieldChecks++;}
 for(let a=1;a<q;a++)if(!M[a].includes(1))fail("inverse");
 const sq=new Set(Array.from({length:q-1},(_,i)=>M[i+1][i+1])),delta=Array.from({length:q-1},(_,i)=>i+1).find(x=>!sq.has(x));
 const frob=x=>M[M[x][x]][x], key=p=>p.slice().sort((a,b)=>a-b).join(","), pals=new Set();
 for(let a=1;a<q;a++)for(let b=a+1;b<q;b++)for(let c=b+1;c<q;c++)for(let d=c+1;d<q;d++)pals.add(key([a,b,c,d]));
 const reps=[];const unseen=new Set(pals);
 while(unseen.size){let k=unseen.values().next().value,p=k.split(",").map(Number),orb=new Set();for(let i=0;i<3;i++){for(let s=1;s<q;s++)orb.add(key(p.map(x=>M[s][x])));p=p.map(frob);}for(let x of orb){if(!unseen.delete(x))fail("orbits");}reps.push({palette:k.split(",").map(Number),orbit:orb.size});}
 const forms={split:(x,y)=>M[x][y],anisotropic:(x,y)=>S[M[x][x]][M[delta][M[y][y]]]};
 const report={field:"F3[t]/(t^3-t-1)",q,delta,fieldChecks,palettes:pals.size,orbits:reps.length,forms:{}};
 for(const [name,Q] of Object.entries(forms)){
  const norm=Array.from({length:N},(_,i)=>Q(Math.floor(i/q),i%q)),count=Array(q).fill(0);for(let x of norm)count[x]++;
  for(let x=1;x<q;x++)if(count[x]!== (name==="split"?26:28))fail("norm counts");
  const diff=Array.from({length:N},(_,a)=>Uint8Array.from({length:N},(_,b)=>norm[q*S[Math.floor(a/q)][Math.floor(b/q)]+S[a%q][b%q]]));
  const hist={}, records=[];let nodes=0, edges=0,max=0;
  for(const {palette,orbit} of reps){
   const pset=new Set(palette),V=Array.from({length:N},(_,i)=>i).filter(i=>pset.has(norm[i])),L=V.length,bits=V.map((_,i)=>1n<<BigInt(i)),idx=new Map(bits.map((x,i)=>[x,i])),adj=V.map((a,i)=>{let mask=0n;for(let j=0;j<L;j++){if(pset.has(diff[a][V[j]]))mask|=bits[j];}return mask;});
   let best=[],thisNodes=0;
   function search(P,chosen){
    thisNodes++;
    if(chosen.length>best.length)best=chosen.slice();
    if(!P)return;
    // Greedy independent-set coloring gives an upper bound for each prefix.
    let rem=P,order=[],bounds=[],color=0;
    while(rem){color++;let avail=rem;while(avail){let b=avail&-avail,i=idx.get(b);order.push(i);bounds.push(color);rem^=b;avail&=~(b|adj[i]);}}
    for(let k=order.length-1;k>=0;k--){if(chosen.length+bounds[k]<=best.length)return;let i=order[k];search(P&adj[i],chosen.concat(i));P&=~bits[i];}
   }
   search((1n<<BigInt(L))-1n,[]);
   const witness=[0,...best.map(i=>V[i])],m=witness.length;
   for(let i=0;i<m;i++)for(let j=0;j<i;j++)if(!pset.has(diff[witness[i]][witness[j]]))fail("witness");
   hist[m]=(hist[m]||0)+orbit;max=Math.max(max,m);nodes+=thisNodes;edges+=L*(L-1)/2;
   records.push({palette,orbit,maximum:m,witness,nodes:thisNodes});
  }
  report.forms[name]={normCounts:count,hist,max,nodes,edges,records};
 }
 return report;
}
console.log(JSON.stringify(replay(),null,2));

// Exact finite check of the free-hyperplane frame and residue quadrangles.
function frame(){
 const require=(b,m)=>{if(!b)throw Error(m)};
 const norm=x=>{let v=x.map(a=>(a%3+3)%3);let c=v.find(a=>a)||0;return v.map(a=>a*c%3)};
 const key=v=>v.join("");const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0)%3;
 const vectors=n=>Array.from({length:3**n},(_,i)=>Array.from({length:n},(_,j)=>Math.floor(i/3**(n-j-1))%3));
 const P=vectors(7).filter(v=>v.find(a=>a)===1);
 const R=Array.from({length:7},(_,i)=>Array.from({length:7},(_,j)=>+(i===j))).concat([[1,1,1,1,0,0,0],[0,0,1,2,0,1,1],[0,1,0,2,1,0,2],[0,1,2,0,2,1,0],[1,0,0,2,2,2,0],[1,0,2,0,1,0,1],[1,2,0,0,0,1,2]]);
 const rs=new Set(R.map(key)),sec=new Map();for(let i=0;i<14;i++)for(let j=i+1;j<14;j++)for(let k of [1,2]){const p=key(norm(R[i].map((a,l)=>a+k*R[j][l])));require(!sec.has(p)&&!rs.has(p),"distinct residue secants");sec.set(p,[i,j])}
 require(sec.size===182,"secant count");
 const X=P.filter(v=>!rs.has(key(v))&&!sec.has(key(v))),xi=new Map(X.map((x,i)=>[key(x),i]));
 const F=P.filter(h=>R.every(r=>dot(h,r)!==0));require(F.length===8,"free hyperplanes");
 const relations=vectors(8).filter(c=>Array.from({length:7},(_,j)=>c.reduce((s,a,i)=>s+a*F[i][j],0)%3).every(v=>v===0));
 require(relations.length===3&&relations[1].every(v=>v!==0),"frame");
 const a=relations[1],T=v=>F.map((h,i)=>a[i]*dot(h,v)%3),TP=P.map(v=>key(norm(T(v))));require(new Set(TP).size===1093&&P.every(v=>T(v).reduce((s,x)=>s+x,0)%3===0),"parity check isomorphism");
 require(R.every(r=>{const t=T(r);return t.filter(v=>v===1).length===4&&t.filter(v=>v===2).length===4}),"balanced residue words");
 const Z=X.filter(v=>T(v).filter(x=>x===0).length===5).map(v=>norm(T(v)));require(Z.length===56&&Z.every(v=>v.every(x=>x===0||x===1)),"triple indicators");
 const zs=new Set(Z.map(key));for(let i=0;i<Z.length;i++)for(let j=i+1;j<Z.length;j++)for(let k of [1,2])require(!zs.has(key(norm(Z[i].map((v,l)=>v+k*Z[j][l])))),"triple indicator cap");
 const Q=Array(X.length).fill(0);let count=0;for(let i=0;i<14;i++)for(let j=i+1;j<14;j++)for(let k=j+1;k<14;k++){const S=new Set(vectors(3).map(([a,b,c])=>key(norm(R[i].map((x,l)=>a*x+b*R[j][l]+c*R[k][l])))));require(S.size===14,"rank three");for(let p of S){const z=xi.get(p);if(z!==undefined){Q[z]++;count++}}}
 const tally={};X.forEach((x,i)=>{let k=T(x).filter(v=>v===0).length+","+Q[i];tally[k]=(tally[k]||0)+1});require(count===1316,"quad count");
 require(JSON.stringify(Object.entries(tally).sort())===JSON.stringify(Object.entries({"0,0":8,"0,4":21,"1,2":168,"2,2":280,"3,0":112,"3,2":168,"4,0":84,"5,0":56}).sort()),"score/quad distribution");
 // Reuse the exact inequalities already independently verified at 06fa3901.
 const inequalities=[[-1653193,[195531,111732,111732,94972,111732,61453]],[-1726308,[121353,132771,142299,115687,102296,89158]],[-1699197,[115989,147501,137881,114993,97744,98408]],[-1697641,[115815,148444,132867,115446,98024,96180]],[-1687284,[111683,152022,133722,115249,96775,100301]],[-1635555,[139494,124455,129032,112685,94377,113993]],[-1721567,[128093,119637,138428,120106,104134,86752]]];
 const counts={};let num=0;
 function scan(p,n){if(p.length===5){const q=p.concat(n),s=q.reduce((a,b,i)=>a+b*i,0);if(s<64||!inequalities.every(([b,c])=>b+q.reduce((a,x,i)=>a+x*c[i],0)>=0))return;counts[s-64]=(counts[s-64]||0)+1;num++;return}for(let k=0;k<=n;k++)scan(p.concat(k),n-k)}
 scan([],17);require(num===118&&JSON.stringify(counts)===JSON.stringify({0:46,1:32,2:21,3:12,4:6,5:1}),"host incidence count");
 return {relation:a,residueSecants:sec.size,parityCheckPoints:TP.length,score5:Z.length,residueTripleQuadrangles:count,tally,freeHyperplaneHostIncidences:counts};
}
console.log(JSON.stringify(frame()));

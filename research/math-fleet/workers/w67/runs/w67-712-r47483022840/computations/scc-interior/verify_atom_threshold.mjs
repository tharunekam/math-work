function checkAtomBound(){
 let seed=712408,graphs=0,squares=0,rows=0,cheap=0,conversions=0,rules=0;
 const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>4)%n;
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 for(let z=0;z<3000;z++){
  let n=2+rand(6),m=2+rand(10),t=1+rand(30),P=[4,6,8][rand(3)];
  const floor=Math.ceil(23*t/(10*P)),ap=Array.from({length:n},()=>floor+rand(12)),bp=Array.from({length:m},()=>1+rand(9));
  const bit=Array.from({length:n},()=>Array.from({length:m},()=>rand(2)));
  const s0=Math.min(...ap),Bo=bp.reduce((v,p)=>v+p,0),U=bit.map(bits=>bp.reduce((v,p,b)=>v+p*(1-bits[b]),0));
  let Q=1n;for(let u of U)if(u)Q=Q*BigInt(u)/gcd(Q,BigInt(u));const den=10n*Q,K=23n*Q;
  const cs=U.map(u=>u<=s0?den*BigInt(P):den*BigInt(P*s0)/BigInt(u));
  const priceMass=bp.map((_,b)=>ap.reduce((v,p,a)=>v+BigInt(p*bit[a][b])*cs[a],0n)),order=bp.map((_,i)=>i).sort((i,j)=>priceMass[i]<priceMass[j]?-1:priceMass[i]>priceMass[j]?1:i-j);
  for(let a=0;a<n;a++){let J=0,II=0,pos=0;for(let i=0;i<m;i++){const b=order[i],l=Math.min(bp[b],Math.max(0,t-pos));
   if(bit[a][b]){II+=l*(2*(t-pos)-l);for(let j=i+1;j<m;j++)if(!bit[a][order[j]])J+=bp[b]*bp[order[j]];}pos+=bp[b];}
   let S=Math.min(Bo,t);if(6n*den*BigInt(Math.max(0,t-U[a])**2)+2n*cs[a]*BigInt(J)<6n*den*BigInt((t-S)**2)+K*BigInt(II))throw Error("prefix inequality");
   rows++;if(cs[a]<K)cheap++;}
  const selected=new Set(),pure=new Set();let Acycle=[];
  for(let u=0;u<n;u++)for(let v=0;v<n;v++)if(u!==v)for(let b=0;b<m;b++)if(!bit[u][b]&&bit[v][b]){let dset=[];for(let d=0;d<m;d++)if(bit[u][d]&&!bit[v][d])dset.push(d);
   let h=dset.reduce((a,d)=>a+bp[d],0);if(cs[v]*BigInt(h)>den*BigInt(P*ap[u]))throw Error("sink price");rules++;
   for(let d of dset){if(u>v)continue;let lo=Math.min(b,d),hi=Math.max(b,d);let fs=[`1 ${u} ${v} ${b}`,`1 ${v} ${u} ${d}`,`0 ${u} ${lo} ${hi}`,`0 ${v} ${lo} ${hi}`];selected.add(fs[rand(4)]);Acycle.push(fs);squares++;}}
  let M=0;for(const f of selected){let [tag,u,v,b]=f.split(" ").map(Number);if(tag){M+=ap[u]*ap[v]*bp[b];for(let d=0;d<m;d++)if(bit[u][d]&&!bit[v][d]){pure.add(`0 ${v} ${Math.min(b,d)} ${Math.max(b,d)}`);conversions++;}}else{M+=ap[u]*bp[v]*bp[b];pure.add(f);}}
  let charge=0n;for(const f of pure){let [,u,v,b]=f.split(" ").map(Number);charge+=cs[u]*BigInt(ap[u]*bp[v]*bp[b]);}
  if(charge>den*BigInt(P*M))throw Error("total conversion");
  for(const fs of Acycle)if(!pure.has(fs[2])&&!pure.has(fs[3]))throw Error("unrepaired square");
  let D=U.reduce((v,u,a)=>v+ap[a]*Math.max(0,t-u)**2,0);for(let b=0;b<m;b++){let u=ap.reduce((v,p,a)=>v+p*bit[a][b],0);D+=bp[b]*Math.max(0,t-u)**2;}
  let L=Bo+ap.reduce((v,p)=>v+p,0);if(3*D+P*M<t**3-Math.max(t-L,0)**3)throw Error("block inequality");graphs++;
 }
 return {graphs,squares,rows,below_target_price_rows:cheap,AAB_sink_budgets:rules,replacement_faces_before_deduplication:conversions,target_price:"23/10",P:[4,6,8],seed:712408};
}

console.log(JSON.stringify(checkAtomBound(), null, 2));

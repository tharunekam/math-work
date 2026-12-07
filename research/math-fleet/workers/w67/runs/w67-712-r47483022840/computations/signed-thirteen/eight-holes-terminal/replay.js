function replayDual(entry,packet){
 const verts=Array.from({length:13},(_,i)=>i),words=entry.signatures,s=v=>v<2?1:0;
 function bits(z){const r=[];while(z){const lo=z&-z;r.push(31-Math.clz32(lo));z^=lo;}return r;}
 const h=words.map(w=>bits(w).length),D=verts.filter(i=>!s(i)&&h[i]===2),V=verts.map(i=>37+s(i)+h[i]),triples=[],setH=new Set(entry.holes);
 for(let i=0;i<13;i++)for(let j=i+1;j<13;j++)for(let k=j+1;k<13;k++)triples.push((1<<i)|(1<<j)|(1<<k));
 const member=new Map(),reps=packet.representatives,from=reps.map(bits);
 let actions=0;
 function perms(map,unused){
 if(unused.length){for(const v of unused)perms(map.concat(v),unused.filter(x=>x!==v));return;}
 const images=words.map((w,v)=>bits(w).reduce((b,k)=>b|(1<<map[k]),0));
 for(let k=0;k<2;k++){const src=verts.filter(v=>s(v)===k).map(v=>images[v]).sort((a,b)=>a-b),dst=verts.filter(v=>s(v)===k).map(v=>words[v]).sort((a,b)=>a-b);if(src.some((n,i)=>n!==dst[i]))return;}
 actions++;for(let c=0;c<reps.length;c++){const [i,j,k]=from[c];
 for(const a of verts)if(s(i)===s(a)&&images[i]===words[a])for(const b of verts)if(a!==b&&s(j)===s(b)&&images[j]===words[b])for(const d of verts)if(d!==a&&d!==b&&s(k)===s(d)&&images[k]===words[d]){
 const T=(1<<a)|(1<<b)|(1<<d);if(member.has(T)&&member.get(T)!==c)throw Error("overlapping orbit");member.set(T,c);
 }}
 }
 perms([],[0,1,2,3,4,5,6,7]);if(!actions||member.size!==286)throw Error("incomplete ordinary orbits");
 const coeff=Array(reps.length).fill(0n);let RHS=0n;
 function high11(H){return [89,92,94,96,98,100,100,101,101,102][Math.min(9,H)];}
 function cap(n,H){switch(n){
 case 4:return 3;case 5:return 7;case 6:return 14;case 7:return H?23:22;case 8:return Math.min(36,34+H);
 case 9:return Math.min(54,48+2*H);case 10:return [66,68,70,72,74,73,75][Math.min(6,H)];
 case 11:return high11(H);case 12:return [120,122,124,126,127,129,130,131,132,132,134,134,136][Math.min(12,H)];default:throw Error("missing order "+n);
 }}
 function pairRange(t){const [v,w]=bits(t),overlap=bits(words[v]&words[w]).length;
 if(D.includes(v)||D.includes(w)){const c=6+s(v)+s(w)+overlap;return[c,c];}
 const H=entry.holes.filter(h=>(h&t)===0).length;return [0,Math.min(11-overlap,high11(H)-169+V[v]+V[w])];}
 function states(t){
  const vs=bits(t);
  if(vs.filter(v=>D.includes(v)).length<2)return setH.has(t)?[-1]:[0,1];
  const ps=vs.map(v=>t^(1<<v)), H=entry.holes.filter(mask=>(t&mask)===0).length;
  const pairQ=ps.reduce((a,p)=>a+pairRange(p)[0]-bits(words[bits(p)[0]]&words[bits(p)[1]]).length,0);
  const pairC=ps.reduce((a,p)=>a+pairRange(p)[0],0), degree=vs.reduce((a,v)=>a+37+s(v),0);
  return (setH.has(t)?[-1]:[0,1]).filter(w=>161-degree+pairQ-w<=[66,67,68,69,70,68,69,68,67][H]&&(w!==1||pairC<=23));
 }
 for(const row of packet.dual){if(!Number.isSafeInteger(row.w)||row.w<=0)throw Error("dual weight");const mul=BigInt(row.w),matches=row.name.split(" ");let bound,mult=1,base=[];
 if(matches[0]==="triple"){const t=+matches[1],isMin=matches[2]==="min";mult=isMin?-1:1;const st=states(t);if(!st.length)throw Error('incompatible marked incidence');bound=isMin?+(st.length===1&&st[0]===1):+st.includes(1);base=[t];}
 else if(matches[0]==="pair"){const t=+matches[1],range=pairRange(t),isMin=matches[2]==="min";mult=isMin?-1:1;bound=range[isMin?0:1];base=triples.filter(q=>(q&t)===t);}
 else if(matches[0]==="vertex"){const v=+matches[1];bound=V[v];mult=matches[2]==="min"?-1:1;base=triples.filter(t=>(t>>v)&1);}
 else if(matches[0]==="subset"){const u=+matches[1];bound=cap(bits(u).length,entry.holes.filter(h=>(u&h)===h).length);base=triples.filter(t=>(t&u)===t);}
 else if(matches[0]==="local"&&matches[1]==="codegree"){const [i,v,w]=matches.slice(2).map(Number),p=(1<<v)|(1<<w);
  if(!D.includes(i)||v===w||v===i||w===i)throw Error("local mark");const clear=255^words[i],hv=bits(clear&words[v]).length,hw=bits(clear&words[w]).length,hwv=bits(clear&words[v]&words[w]).length;
  const hi=(hv===3&&hw-hwv>=2||hw===3&&hv-hwv>=2)?5:((hv+hw<=1||hv===3||hw===3)?6:7);
  bound=hi+hwv;base=triples.filter(t=>(t&p)===p&&!(t>>i&1));
 }
 else if(matches.slice(0,3).join(" ")==="ordinary codegree sum"){const t=+matches[3],pair=bits(t).map(v=>t^(1<<v));bound=Math.min(30,pair.reduce((b,p)=>b+pairRange(p)[1],0));if(bound<=23)throw Error("unneeded lifted clique");base=pair.flatMap(p=>triples.filter(q=>(p&q)===p));for(let j=23;j<bound;j++)base.push(t);}
 else throw Error("unrecognized proof label "+row.name);
 bound*=mult;if(bound!==row.b)throw Error("wrong bound for "+row.name);RHS+=BigInt(bound)*mul;
 for(const t of base){if(!member.has(t))throw Error("unknown ordinary triple");coeff[member.get(t)]+=BigInt(mult)*mul;}
 }
 const low=coeff.reduce((a,b)=>a+(b<0n?b:0n),0n);if(low<=RHS||low.toString()!==String(packet.lower)||RHS.toString()!==String(packet.rhs)||(low-RHS).toString()!==String(packet.gap))throw Error("unverified dual gap");
 return {index:packet.i,orbitClasses:reps.length,usedInequalities:packet.dual.length,lower:low.toString(),rhs:RHS.toString(),gap:(low-RHS).toString()};
}
function viableAfterLocalPairTest(entry){
 const S=entry.signatures,pop=m=>m.toString(2).replace(/0/g,"").length;
 if(entry.s!==1)throw Error("unhandled single-special case");
 for(const hole of entry.holes){const point=Array.from({length:13},(_,i)=>i).filter(i=>hole>>i&1);
   if(point.filter(i=>i>=2&&pop(S[i])===2).length===2&&point.some(i=>i<2))return false;
 }return true;
}
function verifyDualLayer(roster,certificates){
 const indices=roster.map((r,i)=>viableAfterLocalPairTest(r)?i:-1).filter(i=>i>=0);
 const seen=new Set(),checks=certificates.map(c=>{if(seen.has(c.i)||!indices.includes(c.i))throw Error("duplicate or rejected shape "+c.i);seen.add(c.i);return replayDual(roster[c.i],c)});
 if(indices.length!==34||indices.length!==checks.length)throw Error("incomplete case coverage");
 const c=JSON.parse(JSON.stringify(certificates[0]));c.dual[0].b++;let neg=false;try{replayDual(roster[c.i],c)}catch{neg=true;}if(!neg)throw Error("corrupted ceiling accepted");
 return {initial:roster.length,immediate:roster.length-indices.length,indices,checks,alteredRhsRejected:neg};
}
const fs=require("node:fs"),path=require("node:path");
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
const roster=read("305-roster.json");
if(process.argv.includes("graphs")){
 const {allEightGraphs,replayZero}=require("./graph-replay.js");const {L,summary}=allEightGraphs();const r={byOrder:summary,...replayZero(L,roster)};
 if(JSON.stringify(r)!==JSON.stringify(read("graph-receipt.json")))throw Error("incidence census mismatch");console.log(JSON.stringify(r));
}
const r=verifyDualLayer(roster,read("certificates.json"));if(JSON.stringify(r)!==JSON.stringify(read("dual-receipt.json")))throw Error("integer receipt mismatch");
console.log(JSON.stringify(r,null,2));

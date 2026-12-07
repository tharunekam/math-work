function independentRoster(rows){
 const count=m=>{let n=0;while(m){m&=m-1;n++;}return n;},vtx=[0,1,2,3,4,5,6],pairs=[];
 for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)pairs.push((1<<i)|(1<<j));
 const codes=new Map(),hit=Array(rows.length).fill(0);
 const key=(a,b,E)=>[a,b,E.slice().sort((u,v)=>u-v).join(".")].join("/");
 function image(order,m){let s=0;for(let h=0;h<7;h++)if(m>>h&1)s|=1<<order[h];return s;}
 function perm(o,left){if(left.length){for(const u of left)perm(o.concat(u),left.filter(v=>v!==u));return;}
 for(let i=0;i<rows.length;i++){const R=rows[i],E=R.signatures.filter((_,j)=>j>=2).filter(m=>count(m)===2).map(e=>image(o,e)),a=image(o,R.A),b=image(o,R.B);
 for(const k of [key(a,b,E),key(b,a,E)]){if(codes.has(k)&&codes.get(k)!==i)throw Error("duplicate canonical classes");codes.set(k,i);}}
 }perm([],vtx);
 let leaf=0,partial=0;
 for(let a=0;a<=3;a++)for(let b=a;b<=3;b++)for(let h=0;h<=a;h++){
 const A=(1<<a)-1,B=((1<<h)-1)|(((1<<(b-h))-1)<<a),avail=vtx.map(v=>3-(A>>v&1)-(B>>v&1)),E=[];
 const valid=pairs.filter(p=>count(A&~p)<=2&&count(B&~p)<=2);
 function recur(k){
 partial++;if(E.length>11||E.length+Math.floor(avail.reduce((s,n)=>s+n,0)/2)<10-a-b)return;
 if(k===valid.length){if(11-E.length-avail.reduce((s,n)=>s+n,0)<0)return;
 const words=[A,B,...E];for(let v=0;v<7;v++)for(let i=0;i<avail[v];i++)words.push(1<<v);
 const triples=vtx.map(v=>words.reduce((s,w,i)=>s|((w>>v&1)<<i),0));if(new Set(triples).size!==7)return;
 const id=key(A,B,E);if(!codes.has(id))throw Error("unrepresented incidence "+id);hit[codes.get(id)]++;leaf++;return;
 }
 const p=valid[k],v=vtx.filter(i=>p>>i&1);
 recur(k+1);
 if(E.some(q=>!(p&q)&&(count(A&~(p|q))>=2||count(B&~(p|q))>=2||E.some(t=>!(t&(p|q))))))return;
 const limit=Math.min(avail[v[0]],avail[v[1]],11-E.length);
 for(let r=1;r<=limit;r++){avail[v[0]]--;avail[v[1]]--;E.push(p);recur(k+1);}
 for(let r=0;r<limit;r++){E.pop();avail[v[0]]++;avail[v[1]]++;}
 }recur(0);
 }
 if(hit.some(n=>!n))throw Error("extra roster case");
 return {canonical:rows.length,allSpecialPermutations:5040,labelledCompletions:leaf,partialNodes:partial,counts:hit};
}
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
 perms([],[0,1,2,3,4,5,6]);if(!actions||member.size!==286)throw Error("incomplete ordinary orbits");
 const coeff=Array(reps.length).fill(0n);let RHS=0n;
 function high11(H){return [89,92,94,96,98,100,100,101,101,102][Math.min(9,H)];}
 function cap(n,H){switch(n){
 case 4:return 3;case 5:return 7;case 6:return 14;case 7:return H?23:22;case 8:return Math.min(36,34+H);
 case 9:return Math.min(54,48+2*H);case 10:return [66,68,70,72,74,74,75][Math.min(6,H)];
 case 11:return high11(H);case 12:return [120,122,124,126,127,129,130,131,132,132,134,134,136][Math.min(12,H)];default:throw Error("missing order "+n);
 }}
 function pairRange(t){const [v,w]=bits(t),overlap=bits(words[v]&words[w]).length;
 if(D.includes(v)||D.includes(w)){const c=6+s(v)+s(w)+overlap;return[c,c];}
 const H=entry.holes.filter(h=>(h&t)===0).length;return [0,Math.min(11-overlap,high11(H)-168+V[v]+V[w])];}
 function forces(t){const tv=bits(t);for(const k of tv){const [v,w]=tv.filter(i=>i!==k);if(!D.includes(v)||!D.includes(w)||words[v]&words[w])continue;if(s(k)||bits(words[k]&~(words[v]|words[w])).length===2)return true;}return false;}
 for(const row of packet.certificate){if(!Number.isSafeInteger(row.w)||row.w<=0)throw Error("dual weight");const mul=BigInt(row.w),matches=row.name.split(" ");let bound,mult=1,base=[];
 if(matches[0]==="triple"){const t=+matches[1],isMin=matches[2]==="min";mult=isMin?-1:1;bound=isMin?+forces(t):+!setH.has(t);base=[t];}
 else if(matches[0]==="pair"){const t=+matches[1],range=pairRange(t),isMin=matches[2]==="min";mult=isMin?-1:1;bound=range[isMin?0:1];base=triples.filter(q=>(q&t)===t);}
 else if(matches[0]==="vertex"){const v=+matches[1];bound=V[v];mult=matches[2]==="min"?-1:1;base=triples.filter(t=>(t>>v)&1);}
 else if(matches[0]==="subset"){const u=+matches[1];bound=cap(bits(u).length,entry.holes.filter(h=>(u&h)===h).length);base=triples.filter(t=>(t&u)===t);}
 else if(matches.slice(0,3).join(" ")==="ordinary codegree sum"){const t=+matches[3],pair=bits(t).map(v=>t^(1<<v));bound=Math.min(30,pair.reduce((b,p)=>b+pairRange(p)[1],0));if(bound<=23)throw Error("unneeded lifted clique");base=pair.flatMap(p=>triples.filter(q=>(p&q)===p));for(let j=23;j<bound;j++)base.push(t);}
 else throw Error("unrecognized proof label "+row.name);
 bound*=mult;if(bound!==row.b)throw Error("wrong bound for "+row.name);RHS+=BigInt(bound)*mul;
 for(const t of base){if(!member.has(t))throw Error("unknown ordinary triple");coeff[member.get(t)]+=BigInt(mult)*mul;}
 }
 const low=coeff.reduce((a,b)=>a+(b<0n?b:0n),0n);if(low<=RHS||low.toString()!==packet.expectedLower||RHS.toString()!==packet.expectedRhs||(low-RHS).toString()!==packet.gap)throw Error("unverified dual gap");
 return {index:packet.index,orbitClasses:reps.length,usedInequalities:packet.certificate.length,lower:low.toString(),rhs:RHS.toString(),gap:(low-RHS).toString()};
}
const fs=require("node:fs"),path=require("node:path");
function input(name){return JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));}
const roster=input("roster.json"),certificates=input("certificates.json");if(certificates.length!==roster.length)throw Error("missing case");const r=independentRoster(roster);const checks=certificates.map((p,i)=>{if(p.index!==i)throw Error("incorrect index");return replayDual(roster[i],p)});const tampered=JSON.parse(JSON.stringify(certificates[0]));tampered.certificate[0].b++;let bad=false;try{replayDual(roster[0],tampered)}catch{bad=true;}if(!bad)throw Error("mutated dual accepted");console.log(JSON.stringify({roster:r,cases:checks,negativeControlRejected:bad},null,2));

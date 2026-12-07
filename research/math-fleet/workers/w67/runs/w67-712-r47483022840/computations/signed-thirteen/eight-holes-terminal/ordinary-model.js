function h8Bounds(entry){
 const S=entry.signatures,low=[],upp=[],pLo=[],pHi=[],ones=m=>m.toString(2).replace(/0/g,'').length,h=S.map(ones),D=S.map((m,i)=>i>=2&&h[i]===2),cap=[89,92,94,96,98,100,100,101,101,102],V=h.map((e,i)=>e+(i<2?38:37));
 if(entry.s!==1)throw Error("only two-special surviving roster");
 for(let m=0;m<8192;m++){const k=ones(m);if(k===3){low.push(+entry.forced.includes(m));upp.push(+!entry.forbidden.includes(m));}
 if(k===2){const [i,j]=Array.from({length:13},(_,i)=>i).filter(i=>m>>i&1),t=ones(S[i]&S[j]);if(D[i]||D[j]){const c=6+(i<2||j<2?1:0)+t;pLo.push(c);pHi.push(c);}
 else{pLo.push(0);pHi.push(Math.min(11-t,cap[8-ones(S[i]|S[j])]-169+V[i]+V[j]));}}}
 return {low,upp,pLo,pHi};
}
function h8OrdinaryModel(entry,projection){
 const n=13,all=8191,pc=new Uint8Array(8192);for(let m=1;m<=all;m++)pc[m]=pc[m&(m-1)]+1;
 const S=entry.signatures,H=entry.holes,T=[],P=[],index=new Map(),pairs=new Map(),D=S.map((m,i)=>i>=2&&pc[m]===2);
 for(let m=0;m<=all;m++){if(pc[m]===3){index.set(m,T.length);T.push(m)}if(pc[m]===2){pairs.set(m,P.length);P.push(m)}}
 const R=S.map((m,v)=>v<2?38:37),colour=S.map((m,v)=>v<2?256+m:m),sorted=colour.slice().sort((a,b)=>a-b).join(",");
 const transforms=[],used=[],orig=Array.from({length:8},(_,k)=>k);
 function perm(p,bits){if(!bits){const col=S.map((s,v)=>p.reduce((m,val,k)=>m|((s>>k&1)<<val),v<2?256:0));if(col.slice().sort((a,b)=>a-b).join(",")===sorted)transforms.push(col);return;}
 for(let x=0;x<8;x++)if(bits>>x&1){p.push(x);perm(p,bits^(1<<x));p.pop();}}
 perm([],255);function key(mask){let best=null;for(const col of transforms){const a=[];for(let v=0;v<13;v++)if(mask>>v&1)a.push(col[v]);const k=a.sort((a,b)=>a-b).join(".");if(best===null||k<best)best=k;}return best;}
 const sub=(m,k)=>{const a=[];for(let t=m;t;t=(t-1)&m)if(pc[t]===k)a.push(t);return a;};
 const keys=new Map(),options=[],col=T.map(mask=>{const s=key(mask);if(!keys.has(s)){keys.set(s,options.length);options.push(s);}return keys.get(s);});
 const cons=[],repr=new Set();function addCoeff(q,k,a){q.set(k,(q.get(k)||0)+a);}
 function add(map,bound,label){const terms=[...map].filter(([,a])=>a).sort((a,b)=>a[0]-b[0]);const id=terms.join(";")+"="+bound;if(!repr.has(id)){repr.add(id);cons.push({terms,bound,label});}}
 function bounds(map,lo,hi,name){add(map,hi,name+" max");add(new Map([...map].map(([c,t])=>[c,-t])),-lo,name+" min");}
 function counts(arr){const m=new Map();for(const t of arr)addCoeff(m,col[index.get(t)],1);return m;}
 for(let t=0;t<T.length;t++)bounds(new Map([[col[t],1]]),projection.low[t],projection.upp[t],"triple "+T[t]);
 for(let v=0;v<n;v++){const m=counts(T.filter(t=>t>>v&1));bounds(m,R[v]+pc[S[v]],R[v]+pc[S[v]],"vertex "+v);}
 for(let i=0;i<P.length;i++)bounds(counts(T.filter(t=>(P[i]&t)===P[i])),projection.pLo[i],projection.pHi[i],"pair "+P[i]);
 const cap=(n,h)=>n<=6?[0,0,0,1,3,7,14][n]:n===7?(h===0?22:23):n===8?Math.min(36,34+h):n===9?Math.min(54,48+2*h):n===10?[66,68,70,72,74,73,75][Math.min(6,h)]:n===11?[89,92,94,96,98,100,100,101,101,102][Math.min(9,h)]:[120,122,124,126,127,129,130,131,132,132,134,134,136][Math.min(12,h)];
 const usedSub=new Set();for(let m=0;m<=all;m++){const k=pc[m];if(k<4||k>12)continue;const canonical=key(m);if(usedSub.has(canonical))continue;usedSub.add(canonical);
 const E=cap(k,H.filter(h=>(h&m)===h).length);add(counts(sub(m,3)),E,"subset "+m);}
 const known=new Set();for(let j=0;j<T.length;j++){const t=T[j],cls=col[j];if(known.has(cls)||!projection.upp[j])continue;known.add(cls);
 const tPairs=sub(t,2);const M=Math.min(30,tPairs.reduce((s,p)=>s+projection.pHi[pairs.get(p)],0));if(M<=23)continue;
 const q=new Map();for(const p of tPairs)for(const w of T)if((p&w)===p)addCoeff(q,col[index.get(w)],1);addCoeff(q,cls,M-23);add(q,M,"ordinary codegree sum "+t);
 }
 for(let removed=2;removed<n;removed++)if(pc[S[removed]]===2){for(let u=0;u<n;u++)for(let v=0;v<u;v++)if(u!==removed&&v!==removed){
 const pair=(1<<u)|(1<<v),t=pair|(1<<removed),q=counts(T.filter(w=>(w&pair)===pair));addCoeff(q,col[index.get(t)],-1);
 let cap=7;const hu=pc[S[u]&~S[removed]],hv=pc[S[v]&~S[removed]],pairH=pc[S[u]&S[v]&~S[removed]];
 if(hu+hv<=1||hu===3||hv===3)cap=6;
 if(hu===3&&hv-pairH>=2||hv===3&&hu-pairH>=2)cap=5;
 add(q,cap+pairH,"local codegree "+removed+" "+u+" "+v);}}
 return {options,constraints:cons,reps:options.map((_,i)=>T[col.indexOf(i)])};
}

module.exports={h8Bounds,h8OrdinaryModel};

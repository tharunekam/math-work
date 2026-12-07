function basicBounds(entry){
 const S=entry.signatures,holes=entry.holes,N=13,one=z=>z.toString(2).replace(/0/g,"").length;
 const H=S.map(one),D=H.map((h,i)=>h===2&&i>=2),low=[],upp=[],pLo=[],pHi=[];const cap=[89,92,94,96,98,100,100,101,101,102];
 const ordinaryDegree=H.map((h,i)=>(i<2?38:37)+h);
 for(let mask=0;mask<8192;mask++){
 const k=one(mask);if(k!==2&&k!==3)continue;
 const V=Array.from({length:13},(_,i)=>i).filter(v=>mask>>v&1);
 if(k===2){const [i,j]=V,c=one(S[i]&S[j]);
 if(D[i]||D[j]){const x=6+(i<2||j<2?1:0)+c;pLo.push(x);pHi.push(x);}
 else{const hh=7-one(S[i]|S[j]);pLo.push(0);pHi.push(Math.min(11-c,cap[hh]-168+ordinaryDegree[i]+ordinaryDegree[j]));}
 }else{
 let required=false;for(let z=0;z<3;z++){const i=V[z],j=V[(z+1)%3],w=V[(z+2)%3];if(D[i]&&D[j]&&!(S[i]&S[j])&&(w<2||one(S[w]&~(S[i]|S[j]))>=2))required=true;}
 low.push(+required);upp.push(+(!holes.includes(mask)));
 }
 }
 return {low,upp,pLo,pHi};
}
function h7OrdinaryModel(entry,projection){
 const n=13,all=8191,pc=new Uint8Array(8192);for(let m=1;m<=all;m++)pc[m]=pc[m&(m-1)]+1;
 const S=entry.signatures,H=entry.holes,T=[],P=[],index=new Map(),pairs=new Map(),D=S.map((m,i)=>i>=2&&pc[m]===2);
 for(let m=0;m<=all;m++){if(pc[m]===3){index.set(m,T.length);T.push(m)}if(pc[m]===2){pairs.set(m,P.length);P.push(m)}}
 const R=S.map((m,v)=>v<2?38:37),colour=S.map((m,v)=>v<2?128+m:m),sorted=colour.slice().sort((a,b)=>a-b).join(",");
 const transforms=[],used=[],orig=Array.from({length:7},(_,k)=>k);
 function perm(p,bits){if(!bits){const col=S.map((s,v)=>p.reduce((m,val,k)=>m|((s>>k&1)<<val),v<2?128:0));if(col.slice().sort((a,b)=>a-b).join(",")===sorted)transforms.push(col);return;}
 for(let x=0;x<7;x++)if(bits>>x&1){p.push(x);perm(p,bits^(1<<x));p.pop();}}
 perm([],127);function key(mask){let best=null;for(const col of transforms){const a=[];for(let v=0;v<13;v++)if(mask>>v&1)a.push(col[v]);const k=a.sort((a,b)=>a-b).join(".");if(best===null||k<best)best=k;}return best;}
 const sub=(m,k)=>{const a=[];for(let t=m;t;t=(t-1)&m)if(pc[t]===k)a.push(t);return a;};
 const keys=new Map(),options=[],col=T.map(mask=>{const s=key(mask);if(!keys.has(s)){keys.set(s,options.length);options.push(s);}return keys.get(s);});
 const cons=[],repr=new Set();function addCoeff(q,k,a){q.set(k,(q.get(k)||0)+a);}
 function add(map,bound,label){const terms=[...map].filter(([,a])=>a).sort((a,b)=>a[0]-b[0]);const id=terms.join(";")+"="+bound;if(!repr.has(id)){repr.add(id);cons.push({terms,bound,label});}}
 function bounds(map,lo,hi,name){add(map,hi,name+" max");add(new Map([...map].map(([c,t])=>[c,-t])),-lo,name+" min");}
 function counts(arr){const m=new Map();for(const t of arr)addCoeff(m,col[index.get(t)],1);return m;}
 for(let t=0;t<T.length;t++)bounds(new Map([[col[t],1]]),projection.low[t],projection.upp[t],"triple "+T[t]);
 for(let v=0;v<n;v++){const m=counts(T.filter(t=>t>>v&1));bounds(m,R[v]+pc[S[v]],R[v]+pc[S[v]],"vertex "+v);}
 for(let i=0;i<P.length;i++)bounds(counts(T.filter(t=>(P[i]&t)===P[i])),projection.pLo[i],projection.pHi[i],"pair "+P[i]);
 const cap=(n,h)=>n<=6?[0,0,0,1,3,7,14][n]:n===7?(h===0?22:23):n===8?Math.min(36,34+h):n===9?Math.min(54,48+2*h):n===10?[66,68,70,72,74,74,75][Math.min(6,h)]:n===11?[89,92,94,96,98,100,100,101,101,102][Math.min(9,h)]:[120,122,124,126,127,129,130,131,132,132,134,134,136][Math.min(12,h)];
 const usedSub=new Set();for(let m=0;m<=all;m++){const k=pc[m];if(k<4||k>12)continue;const canonical=key(m);if(usedSub.has(canonical))continue;usedSub.add(canonical);
 const E=cap(k,H.filter(h=>(h&m)===h).length);add(counts(sub(m,3)),E,"subset "+m);}
 const known=new Set();for(let j=0;j<T.length;j++){const t=T[j],cls=col[j];if(known.has(cls)||!projection.upp[j])continue;known.add(cls);
 const tPairs=sub(t,2);const M=Math.min(30,tPairs.reduce((s,p)=>s+projection.pHi[pairs.get(p)],0));if(M<=23)continue;
 const q=new Map();for(const p of tPairs)for(const w of T)if((p&w)===p)addCoeff(q,col[index.get(w)],1);addCoeff(q,cls,M-23);add(q,M,"ordinary codegree sum "+t);
 }
 return {options,constraints:cons};
}
module.exports={basicBounds,h7OrdinaryModel};

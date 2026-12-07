function canonGraph(G,colours){
 const n=G.length;let C=colours.map(x=>String(x));
 for(let pass=0;pass<n;pass++){
 const sig=C.map((v,i)=>v+":"+G[i].flatMap((w,j)=>Array(w).fill(C[j])).sort().join("."));
 const ord=[...new Set(sig)].sort();const next=sig.map(v=>String.fromCharCode(65+ord.indexOf(v)));if(new Set(next).size===new Set(C).size){C=next;break;}C=next;
 }
 const order=[],pool=Array.from({length:n},(_,i)=>i);let best=undefined;
 function go(left,prefix){
 if(!left.length){if(best===undefined||prefix<best)best=prefix;return;}
 let min=left.map(i=>C[i]).sort()[0];for(const v of left)if(C[v]===min){
 const extra=String.fromCharCode(65+colours[v])+order.map(u=>G[u][v]).join(""),p=prefix+extra+"/";
 if(best!==undefined&&p>best.slice(0,p.length))continue;order.push(v);go(left.filter(u=>u!==v),p);order.pop();
 }
 }go(pool,"");return best;
}
function allEightGraphs(){
 let L=[[]],summary=[];
 for(let n=0;n<8;n++){const next=new Map();for(const G of L){const degree=G.map(row=>row.reduce((a,b)=>a+b,0)),adj=new Array(n).fill(0);
 function take(i,total){if(i===n){
 const H=G.map((row,j)=>row.concat(adj[j]));H.push(adj.concat(0));const key=canonGraph(H,H.map(()=>0));if(!next.has(key))next.set(key,H);return;}
 for(let x=0;x<=3-total&&x<=3-degree[i];x++){adj[i]=x;take(i+1,total+x);}
 }take(0,0);}
 summary.push(next.size);L=[...next.values()];
 }return {L,summary};
}
function canonicalMarked(S,s){
 const start=s===2?1:2,A=S[0],B=start===2?S[1]:0,G=Array.from({length:8},()=>Array(8).fill(0));
 for(const word of S.slice(start)){const vs=[];for(let h=0;h<8;h++)if(word>>h&1)vs.push(h);
 if(vs.length===2){const [a,b]=vs;G[a][b]++;G[b][a]++;}else if(vs.length>2)throw Error("unexpected triple point");}
 const color=(aa,bb)=>G.map((_,v)=>(aa>>v&1)+2*(bb>>v&1));let x=canonGraph(G,color(A,B));
 if(start===2){const y=canonGraph(G,color(B,A));if(y<x)x=y;}return start+"/"+x;
}
function replayZero(Gset,roster){
 const cnt=m=>{let n=0;while(m){n++;m&=m-1;}return n;},known=new Map(),hit=Array(roster.length).fill(0);
 for(let i=0;i<roster.length;i++){const k=canonicalMarked(roster[i].signatures,roster[i].s);if(known.has(k))throw Error("duplicate target"+i);known.set(k,i);}
 const fc=[66,67,68,69,70,68,69,68,67],verts=Array.from({length:13},(_,i)=>i);let total=0,triples=0,retained=0;
 for(const G of Gset){const edges=[];for(let i=0;i<8;i++)for(let j=0;j<i;j++)for(let k=0;k<G[i][j];k++)edges.push((1<<i)|(1<<j));
 const k=edges.length,d=G.map(r=>r.reduce((a,b)=>a+b,0)),free=Array.from({length:256},(_,m)=>m).filter(m=>d.every((c,i)=>c+(m>>i&1)<=3));
 for(const s of [1,2]){const K=s===2?1:2,max=13-K;if(k>max)continue;const spec=free.filter(m=>cnt(m)<=(s===2?4:5)&&edges.every(t=>cnt(m&~t)<=3&&5-s-2*cnt(m&t)>=0));
 for(let ai=0;ai<spec.length;ai++){const A=spec[ai],second=K===1?[0]:spec.slice(ai);
 for(const B of second){const left=d.map((v,i)=>3-v-(A>>i&1)-(B>>i&1));if(left.some(v=>v<0))continue;
 const empty=13-K-k-left.reduce((a,b)=>a+b,0);if(empty<0)continue;const S=[...(K===1?[A]:[A,B]),...edges,...left.flatMap((v,i)=>Array(v).fill(1<<i)),...Array(empty).fill(0)];
 const holes=Array.from({length:8},(_,v)=>S.reduce((m,h,i)=>m|((h>>v&1)<<i),0));if(new Set(holes).size!==8)continue;
 const isD=v=>v>=K&&v<K+k;
 const q=(a,b)=>isD(a)||isD(b)?6+(a<K||b<K?s:0):undefined;
 const forced=new Set();let ok=true;total++;
 for(let a=0;a<13&&ok;a++)for(let b=0;b<a&&ok;b++)for(let c=0;c<b&&ok;c++){
 if(+isD(a)+(+isD(b))+(+isD(c))<2)continue;const t=(1<<a)|(1<<b)|(1<<c),H=holes.filter(h=>(h&t)===0).length,rr=[a,b,c].reduce((p,v)=>p+37+(v<K?s:0),0),Q=q(a,b)+q(a,c)+q(b,c),C=Q+cnt(S[a]&S[b])+cnt(S[a]&S[c])+cnt(S[b]&S[c]);
 const states=(holes.includes(t)?[-1]:[0,1]).filter(w=>161-rr+Q-w<=fc[H]&&(w!==1||C<=23));
 if(!states.length)ok=false;else if(states.length===1&&states[0]===1)forced.add(t);
 }
 if(!ok)continue;triples++;
 for(const t of forced)for(const i of verts)if(!(t>>i&1)){const u=t|1<<i;if(verts.filter(v=>u>>v&1).every(v=>forced.has(u^(1<<v))))ok=false;}
 if(!ok)continue;const code=canonicalMarked(S,s);if(!known.has(code))throw Error("missing marked class "+code);hit[known.get(code)]++;retained++;
 }}}
 }
 if(hit.some(n=>!n))throw Error("extra retained class");return {graphs:Gset.length,wellformed:total,afterTripleTests:triples,acceptedLabelled:retained,canonical:hit.length,frequencies:hit};
}
module.exports={allEightGraphs,canonicalMarked,replayZero};

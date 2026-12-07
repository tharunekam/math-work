function narrowGapClauses(S,seed,missing){const L=seed.map(t=>t[0]).concat(missing),clauses=[],seen=new Set();
 function test(d,H,flanks){if(d<=0||H<=0)return null;const data=L.filter(k=>!flanks.includes(k)&&k<=d),n=data.length,up=Array(n+1),down=Array(n+1),keep=(1n<<BigInt(d+1))-1n;up[0]=1n;
 for(let j=0;j<n;j++){const k=BigInt(data[j]),v=up[j];up[j+1]=(v|(v<<k)|(v<<(k+1n)))&keep;}
 down[n]=1n<<BigInt(d);if(!(up[n]&down[n]))return 'no one-row width sum';for(let j=n-1;j>=0;j--){const k=BigInt(data[j]),v=down[j+1];down[j]=v|(v>>k)|(v>>(k+1n));}
 let total=0;for(let j=0;j<n;j++){const k=data[j];let best=0,tall=0;for(const w of[k,k+1])if(w<=d&&((up[j]<<BigInt(w))&down[j+1])){const h=2*k+1-w;best=Math.max(best,w*Math.min(h,H));tall=Math.max(tall,h);}
 if(!(up[j]&down[j+1])&&tall<H)return 'indispensable single tile cannot span the corridor';total+=best;}if(total<d*H)return 'insufficient area of viable row participants';return null;}
 function add(c,d,h,ax,tags){const ids=c.filter(i=>i>=0).sort((a,b)=>a-b),key=ids.join(',');if(seen.has(key))return;const reason=test(d,h,ids.map(i=>seed[i][0]));if(reason){seen.add(key);clauses.push({indices:ids,labels:ids.map(i=>seed[i][0]),axis:ax,thickness:d,overlap:h,reason,tags});}}
 for(const dimension of [1,2]){const other=3-dimension,w=dimension+2,h=other+2;for(let i=0;i<seed.length;i++){const a=seed[i];add([i],a[dimension],a[h],dimension,'low board wall');add([i],S-a[dimension]-a[w],a[h],dimension,'high board wall');for(let j=0;j<seed.length;j++){if(i===j)continue;const b=seed[j],d=b[dimension]-a[dimension]-a[w],H=Math.min(a[other]+a[h],b[other]+b[h])-Math.max(a[other],b[other]);if(d>0&&H>0)add([i,j],d,H,dimension,'two fixed seed rectangles');}}}
 return clauses;
}
function minimumCovers(clauses,n){const bits=Array.from({length:n},(_,i)=>1n<<BigInt(i)),single=clauses.filter(c=>c.indices.length===1).reduce((a,c)=>a|bits[c.indices[0]],0n),edges=clauses.filter(c=>c.indices.length===2).map(c=>bits[c.indices[0]]|bits[c.indices[1]]),pop=v=>{let k=0;for(;v;v&=v-1n)k++;return k;};let best=n+1,set=new Set(),nodes=0;
 function recur(m){nodes++;const k=pop(m);if(k>best)return;const rem=edges.filter(e=>!(e&m));if(!rem.length){if(k<best){best=k;set=new Set();}set.add(m.toString(16));return;}let matching=0,used=0n;for(const e of rem)if(!(used&e)){used|=e;matching++;}if(k+matching>best)return;
 let p=0n,deg=0;for(const b of bits){let d=0;for(const e of rem)if(e&b)d++;if(d>deg){p=b;deg=d;}}
 const nbr=rem.reduce((v,e)=>e&p?v|(e^p):v,0n);recur(m|p);recur(m|nbr);}
 recur(single);return{best,minimum:[...set],nodes,single:single.toString(16),edges:edges.length};}
function coversAtLevel(S,seed,goal,clauses,origin,solver,level,cap){const bs=seed.map((v,i)=>1n<<BigInt(i)),E=clauses.map(c=>c.indices.reduce((a,i)=>a|bs[i],0n)),req=origin.map(x=>BigInt('0x'+x)),pop=v=>{let k=0;for(;v;v&=v-1n)k++;return k;},o={level,tree:0,allVertexCovers:0,originRejected:0,geometry:0,nodes:0,limited:[],witness:null};
 function check(m){o.allVertexCovers++;if(!req.some(q=>(q&m)===q)){o.originRejected++;return;}const fixed=seed.filter((r,i)=>!(m&bs[i])),pool=goal.concat(seed.filter((r,i)=>m&bs[i]).map(v=>v[0]));const r=solver(S,fixed,pool,cap);o.geometry++;o.nodes+=r.nodes;if(r.limit)o.limited.push(m.toString(16));if(r.answer)o.witness=r.answer;}
 function go(m,excluded){if(o.witness)return;o.tree++;const size=pop(m);if(size>level)return;const rem=E.filter(e=>!(e&m));if(!rem.length){const extra=bs.filter(b=>!((m|excluded)&b)),missing=level-size;function choose(a,left,q){if(!left){check(q);return;}for(let j=a;j<=extra.length-left;j++){choose(j+1,left-1,q|extra[j]);if(o.witness)return;}}choose(0,missing,m);return;}let lower=0,matched=0n;for(const e of rem)if(!(matched&e)){matched|=e;lower++;}if(size+lower>level)return;
 const deg=bs.map(b=>rem.reduce((s,e)=>s+Number(!!(e&b)),0)),x=deg.indexOf(Math.max(...deg)),bit=bs[x],adj=rem.reduce((s,e)=>e&bit?s|(e^bit):s,0n);if(!(excluded&bit))go(m|bit,excluded);if(!(excluded&adj))go(m|adj,excluded|bit);}
 go(0n,0n);return o;}
export{narrowGapClauses,minimumCovers,coversAtLevel};

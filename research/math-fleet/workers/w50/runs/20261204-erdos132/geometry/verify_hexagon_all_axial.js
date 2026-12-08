function axialHexagon(){
 const F=1n<<512n,Pt=x=>[BigInt(x)*F,BigInt(x)*F],min=a=>a.reduce((u,v)=>u<v?u:v),max=a=>a.reduce((u,v)=>u>v?u:v),floor=(x,y)=>x>=0n?x/y:-((-x+y-1n)/y),ceil=(x,y)=>-floor(-x,y);
 const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b)),scale=(a,b)=>{b=BigInt(b);return b>=0n?[a[0]*b,a[1]*b]:[a[1]*b,a[0]*b]},div=(a,b)=>[floor(a[0],BigInt(b)),ceil(a[1],BigInt(b))],mul=(a,b)=>{const v=a.flatMap(x=>b.map(y=>x*y));return [floor(min(v),F),ceil(max(v),F)]};
 const isqrt=n=>{if(!n)return 0n;let u=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const v=(u+n/u)>>1n;if(v>=u)return u;u=v;}};
 function solve(a,b,c){if(a<0)return solve(-a,-b,neg(c));if(!a){if(!b)return [];return [b>0?div(neg(c),b):div(c,-b)];}const disc=sub(Pt(b*b),scale(c,4*a));if(disc[1]<0n)return [];const lo=isqrt((disc[0]<0n?0n:disc[0])*F),hi=isqrt(disc[1]*F)+1n,base=Pt(-b);return [div(add(base,[lo,hi]),2*a),div(add(base,[-hi,-lo]),2*a)];}
 const types=[{d:1,b:[-2,-1,1,2],v:[[1,0],[0,1],[-1,1],[-1,0],[0,-1],[1,-1]]},{d:3,b:[-3,0,3],v:[[1,1],[-1,2],[-2,1],[-1,-1],[1,-2],[2,-1]]}];
 const overlap=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
 function canonical(v){const a=v.filter(x=>x[1]>0n&&!overlap(x,Pt(0))).sort((x,y)=>x[0]<y[0]?-1:1),out=[];for(const x of a){if(x[1]-x[0]>F/(1n<<160n))throw Error('wide coordinate interval');if(!out.length||!overlap(out.at(-1),x))out.push(x);else{const z=out.at(-1);z[0]=max([z[0],x[0]]);z[1]=min([z[1],x[1]]);}}return out;}
 function primary(T){const rad=[];
 for(const k of [1,3,4]){for(const old of [1,3,4])rad.push(...solve(k*T.d,0,Pt(-old)));for(const b of T.b)rad.push(...solve((k-1)*T.d,-b,Pt(-1)));}
 for(const U of types)for(const b of T.b)for(const c of T.b)for(const e of U.b)for(const f of U.b){let i=b-c,j=e-f;if(!i||!j||i*j<=0)continue;const den=T.d*j*j-U.d*i*i,num=e*i*j-b*j*j;if(den)rad.push(div(Pt(den<0?-num:num),Math.abs(den)));}
 return canonical(rad);
 }
 const norm=(x,y)=>add(add(mul(x,x),mul(x,y)),mul(y,y)),N=(v,w)=>norm(sub(v[0],w[0]),sub(v[1],w[1])),sp=(T,t)=>T.b.map(b=>add(Pt(1),add(scale(mul(t,t),T.d),scale(t,b))));
 function grade(T,t){
 const old=[1,3,4].map(Pt),fresh=sp(T,t);
 if(fresh.some(f=>old.some(o=>overlap(f,o))))return null;
 const pins=types[0].v.map(v=>v.map(Pt)),s=T.v[0].map(c=>scale(t,c)),orig=[...pins,s];
 const positions=[];
 for(const U of types){const vals=[];for(const v of fresh)for(const b of U.b)vals.push(...solve(U.d,b,sub(Pt(1),v)));for(const u of canonical(vals)){
 const ss=sp(U,u);if(ss.some(f=>old.some(o=>overlap(f,o))))continue;
 if(overlap(scale(mul(u,u),U.d),Pt(1)))continue;
 for(const dir of U.v){const v=dir.map(a=>scale(u,a));if(v.every((x,i)=>overlap(x,s[i])))continue;positions.push(v);}
 }}
 positions.push([Pt(0),Pt(0)]);
 const intervals=[];const record=x=>{intervals.push(x);return x;};const C=[...old,...fresh].map(record),S=positions.map(v=>orig.map(w=>record(N(v,w)))),edges=positions.map((v,i)=>positions.slice(0,i).map(w=>record(N(v,w))));
 const colors=new Map();let right=null,id=-1;
 for(const x of intervals.sort((a,b)=>a[0]<b[0]?-1:1)){if(right===null||x[0]>right){id++;right=x[1];}else right=max([right,x[1]]);colors.set(x,id);}
 const K=new Set(C.map(x=>colors.get(x)));if(K.size!==C.length)throw Error('initial labels not separated');
 const Scol=S.map(row=>[...new Set(row.map(x=>colors.get(x)))]),E=edges.map(row=>row.map(x=>colors.get(x)));
 const ok=positions.map((v,i)=>i).filter(i=>new Set([...K,...Scol[i]]).size<=8);
 let largest=0,nodes=0;function dfs(sel,avail,col){nodes++;largest=Math.max(sel.length,largest);for(let j=0;j<avail.length&&sel.length+avail.length-j>largest;j++){const i=avail[j],c=new Set([...col,...Scol[i],...sel.map(k=>E[i][k])]);if(c.size<=8)dfs([...sel,i],avail.slice(j+1),c);}}
 dfs([],ok,K);
 const multiplicities={},rareCounts=new Set();
 function integer6(x){const v=ceil(x[0]*6n,F),w=floor(x[1]*6n,F);if(v!==w)throw Error('additional site is not sixth-integral');return Number(v);}
 function score(sel){const V=[...orig,...sel.map(i=>positions[i])].map(v=>v.map(integer6));if(new Set(V.map(v=>v.join(','))).size!==V.length)throw Error('duplicate site');const C=new Map();
 for(let i=0;i<V.length;i++)for(let j=0;j<i;j++){const x=V[i][0]-V[j][0],y=V[i][1]-V[j][1],n=x*x+x*y+y*y;C.set(n,(C.get(n)||0)+1);}
 if(C.size>8)return;const rare=[...C.values()].filter(n=>n<=V.length).length;rareCounts.add(rare);multiplicities[V.length]=(multiplicities[V.length]||0)+1;}
 function all(sel,avail,col){if(sel.length>=10)score(sel);for(let j=0;j<avail.length&&sel.length+avail.length-j>=10;j++){const i=avail[j],c=new Set([...col,...Scol[i],...sel.map(k=>E[i][k])]);if(c.size<=8)all([...sel,i],avail.slice(j+1),c);}}
 if(largest>=10)all([],ok,K);
 return {type:T.d,t:num(t),positions:positions.length,eligible:ok.length,total:7+largest,nodes,multiplicities,rareCounts:[...rareCounts]};}
 function num(t){return Number(t[0]*1000000000000n/F)/1e12;}
 return {primary,types,grade};
}
const assert=require('node:assert/strict');
const H=axialHexagon();for(const T of H.types){const seeds=H.primary(T);const rows=seeds.map(t=>H.grade(T,t)).filter(Boolean);const big=rows.filter(x=>x.total>=17);assert.equal(seeds.length,T.d===1?23:15);assert.equal(rows.length,T.d===1?20:14);assert.equal(big.length,T.d===1?1:3);for(const r of big){assert.equal(r.total,19);assert.deepEqual(r.multiplicities,{17:66,18:12,19:1});assert.deepEqual(r.rareCounts,[4]);}console.log(JSON.stringify({type:T.d,primary:seeds.length,rows}));}

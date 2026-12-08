function verify(){
 const p=[1,3,9,27,81,243,729],N=2187;
 const V=Array.from({length:N},(_,i)=>p.map(x=>Math.floor(i/x)%3));
 const enc=v=>v.reduce((s,x,j)=>s+x*p[j],0),norm=V.map(v=>(v[5]||v[6])===2?enc(v.map(x=>2*x%3)):enc(v));
 const add=(a,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3);
 const neg=a=>add(a,a);
 const mul=(a,b)=>((9+(a%3)*(b%3)-Math.floor(a/3)*Math.floor(b/3))%3)+3*((a%3*Math.floor(b/3)+b%3*Math.floor(a/3))%3);
 const square=a=>mul(a,a),cube=a=>mul(square(a),a);
 // case b=1,d=0. Explicit linear action on physical coordinates.
 function act(x,a){
  const u=x%9,v=Math.floor(x/9)%3,k=Math.floor(x/27)%9,t=Math.floor(x/243);
  return add(u,add(mul(a,k),add(neg(mul(square(a),t)),mul(cube(a),t))))+9*v+27*add(k,mul(a,t))+243*t;
 }
 const points=Array.from({length:N},(_,i)=>i).filter(i=>i>=243&&norm[i]===i);
 const label=new Int16Array(N).fill(-1),os=[];
 for(const x of points){if(label[x]>=0)continue;const o=Array.from({length:9},(_,a)=>act(x,a));if(new Set(o).size!==9)throw Error("orbit");for(const y of o){if(label[y]>=0)throw Error("overlap");label[y]=os.length}os.push(o)}
 const n=os.length;if(n!==108||points.length!==972)throw Error("domain");
 const idx=(a,b,c)=>(a*n+b)*n+c,bad=new Uint8Array(n**3);
 for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){const x=points[i],y=points[j],a=label[x],b=label[y];for(const s of [1,2]){
  const z=norm[enc(V[x].map((v,k)=>(v+s*V[y][k])%3))],c=label[z];if(c<0)continue;for(const [i,j,k] of [[a,b,c],[a,c,b],[b,a,c],[b,c,a],[c,a,b],[c,b,a]])bad[idx(i,j,k)]=1;
 }}
 const bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),bindex=new Map(bit.map((b,i)=>[b,i]));
 const single=a=>!bad[idx(a,a,a)],pair=(a,b)=>!bad[idx(a,a,b)]&&!bad[idx(a,b,b)];
 const nodes=os.map((_,i)=>i).filter(single);
 const ps=nodes.map(a=>nodes.reduce((m,b)=>a!==b&&pair(a,b)?m|bit[b]:m,0n));
 const ts=nodes.map(a=>nodes.map(b=>nodes.reduce((m,c)=>a!==c&&b!==c&&!bad[idx(a,b,c)]?m|bit[c]:m,0n)));
 function pc32(x){x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24}
 function pc(x){let s=0;while(x){s+=pc32(Number(x&0xffffffffn));x>>=32n}return s}
 const counts=Array(13).fill(0);
 function visit(s,c){counts[s.length]++;if(s.length===12)return true;while(pc(c)+s.length>=12){
 const b=c&-c,i=bindex.get(b);c^=b;let cc=c&ps[i];for(const j of s)cc&=ts[i][j];if(visit([...s,i],cc))return true
 }return false}
 const r=label[243],exists=visit([r],ps[r]),pairs=ps.reduce((s,m)=>s+pc(m),0)/2;
 if(exists||nodes.length!==108||pairs!==5562)throw Error("unexpected");
 return {points:points.length,orbits:n,singles:nodes.length,pairs,root:r,exists,counts,total:counts.reduce((a,b)=>a+b,0)}
}
console.log(JSON.stringify(verify(),null,2));

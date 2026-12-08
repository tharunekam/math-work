// Exact finite-field obstructions to three points on a common prescribed circle.
// Frozen input: alonamit1729/planar-distance-sets@f60293a1805d5574a842e128c09d9d1d884dc78c.
// Four-hue data are the corresponding projections of certificates/L8.json and fourteen/solutions8.json.
// Five-hue data are read from data/L10.json and data/solutions.json, all under seven-distances/.
// Integers stay below 2^53. All polynomial coefficients are stored in increasing degree order.
// An empty Heron list means every triple has gcd 1 with the defining polynomial modulo 1009.
const p=1009,mod=x=>(x%p+p)%p, ip=x=>{let z=1;for(let j=0;j<p-2;j++)z=mod(z*x);return z;}, rat=x=>{const[a,b='1']=String(x).split('/');return mod(+a*ip(mod(+b)));};
const tr=a=>{a=a.map(mod);while(a.length&&a.at(-1)===0)a.pop();return a;},add=(a,b,sg=1)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+sg*(b[i]||0))), mul=(a,b)=>{const c=new Array(a.length+b.length).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return tr(c);};
const rem=(a,b)=>{a=tr(a);const i=ip(b.at(-1));while(a.length>=b.length){const n=a.length-b.length,q=mod(a.at(-1)*i);for(let j=0;j<b.length;j++)a[n+j]-=q*b[j];a=tr(a);}return a;};
const gcd=(a,b)=>{while(b.length){const d=rem(a,b);a=b;b=d;}return a;};
const run=(F,P)=>{const out=P.map(()=>[]);for(let h=0;h<P.length;h++)for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++)for(let k=j;k<P.length;k++){const a=P[i],b=P[j],c=P[k],s=add(add(mul(a,b),mul(a,c)),mul(b,c));const d=add(add(s,s),add(add(mul(a,a),mul(b,b)),mul(c,c)),-1);const H=add(mul(P[h],d),mul(mul(a,b),c),-1);if(gcd(F,tr(H)).length>1)out[h].push([i,j,k]);}return out;};const polys={7:[-1,-2,1,1],8:[-2,0,1],9:[1,-3,0,1],10:[-1,-1,1],11:[1,3,-3,-4,1,1],12:[-3,0,1],13:[-1,3,6,-4,-5,1,1],14:[1,-2,-1,1],15:[1,4,-4,-1,1]};function circular(m,center=false){const F=polys[m].map(mod),P=[],n=Math.floor(m/2);let a=[2],b=[0,1];for(let k=1;k<=n;k++){P.push(rem(add([2],b,-1),F));[a,b]=[b,rem(add(mul(b,[0,1]),a,-1),F)];}if(center&&!P.some(x=>x.length===1&&x[0]===1))P.push([1]);return {m,center,P,thin:run(F,P).flatMap((x,i)=>x.length?[]:[i+1])};}
// The full four-pin check is used only on eight-point word 495. Its first
// and fourth labels each have a pin but no set can have more such edges than sites.
function profiles(P0,prime){
 const m=x=>(x%prime+prime)%prime;
 const inv=x=>{let y=1,a=m(x),n=prime-2;while(n){if(n%2)y=m(y*a);a=m(a*a);n=Math.floor(n/2);}return y;};
 const P=P0.map(m),col=new Map(P.map((x,i)=>[x,i])),out=P.map(()=>({pins:0,visits:0,best:-1,bySize:{}}));
 if(col.size!==P.length||col.has(0))throw Error('singular specialization');
 for(let r=0;r<P.length;r++){const R=P[r];
 for(let i=0;i<P.length;i++)for(let j=i;j<P.length;j++)for(let k=j;k<P.length;k++){const a=P[i],b=P[j],c=P[k],d=m(a+b-c),det=m(4*a*b-d*d);if(m(R*det)!==m(m(a*b)*c))continue;
 if(!det)throw Error('degenerate circumtriangle');
 const v=inv(det),bil=(x,y,z,t)=>m(v*m(m(b*x)*z+m(a*y)*t-m(d*inv(2))*m(x*t+y*z)));
 const pts=[[0,0],[m(2*a),d],[d,m(2*b)]];
 for(const u of P)for(const w of P)for(const q of P){const X=m(a+u-w),Y=m(b+u-q);if(bil(X,Y,X,Y)===u)pts.push([X,Y]);}
 const center=pts.findIndex(([x,y])=>x===a&&y===b);if(center<0)throw Error('missing center');
 const seed=[0,1,2,center],edge=pts.map(([x,y])=>pts.map(([z,t])=>col.get(bil(m(x-z),m(y-t),m(x-z),m(y-t)))??-1));
 const candidates=pts.map((_,i)=>i).filter(i=>!seed.includes(i)&&seed.every(j=>edge[i][j]>=0));
 const initial=seed.reduce((s,v,i)=>s+seed.slice(0,i).filter(w=>edge[v][w]===r).length,0),s=out[r];s.pins++;
 function walk(active,e){const n=seed.length;s.visits++;s.best=Math.max(s.best,e-n);s.bySize[n]=Math.max(s.bySize[n]||0,e);
 for(let j=0;j<active.length;j++){const x=active[j],f=e+seed.filter(y=>edge[x][y]===r).length;seed.push(x);walk(active.slice(j+1).filter(y=>edge[x][y]>=0),f);seed.pop();}}walk(candidates,initial);
 }}return out;
}
function ofRecord(rec) {
 const {f,lengths}=rec.solutions[0];
 const polynomials=lengths.map(x=>Array.isArray(x)?x.map(rat):[rat(x)]);
 const answer=run(f?f.map(rat):[0,1],polynomials);
 return {index:rec.index,thin:answer.flatMap((hits,i)=>hits.length?[]:[i])};
}
const four=[{"index":0,"solutions":[{"f":null,"lengths":["1","3","4","7"]}]},{"index":60,"solutions":[{"f":null,"lengths":["1","3/7","1/7","4/7"]}]},{"index":138,"solutions":[{"f":null,"lengths":["1","7","3","4"]}]},{"index":188,"solutions":[{"f":["1","-4","1"],"lengths":[["1","0"],["2","0"],["4","-1"],["0","1"]]}]},{"index":494,"solutions":[{"f":["1","-14","1"],"lengths":[["1","0"],["1/4","1/4"],["1/2","1/2"],["0","1"]]}]},{"index":495,"solutions":[{"f":["1","-4","1"],"lengths":[["1","0"],["1/2","0"],["0","1/2"],["0","1"]]}]},{"index":555,"solutions":[{"f":["-7","14","-7","1"],"lengths":[["1","0","0"],["0","4","-1"],["7","-5","1"],["0","1","0"]]}]},{"index":563,"solutions":[{"f":["1/8","-1","1"],"lengths":[["1","0"],["1","-1"],["0","1"],["1/2","0"]]}]},{"index":672,"solutions":[{"f":null,"lengths":["1","3/7","1/7","4/7"]}]},{"index":692,"solutions":[{"f":["-9","18","-9","1"],"lengths":[["1","0","0"],["-2","3","-1/3"],["1","-1","1/3"],["0","1","0"]]}]},{"index":741,"solutions":[{"f":null,"lengths":["1","7/4","3/4","1/4"]}]},{"index":981,"solutions":[{"f":null,"lengths":["1","4/3","7/3","1/3"]}]},{"index":999,"solutions":[{"f":null,"lengths":["1","7/3","4/3","1/3"]}]},{"index":1254,"solutions":[{"f":null,"lengths":["1","1/3","4/3","7/3"]}]}],five=[{"index":6,"solutions":[{"f":null,"lengths":["1","1/3","4/3","7/3","3"]}]},{"index":19,"solutions":[{"f":["1","-18","1"],"lengths":[["1","0"],["1/2","1/2"],["3/8","1/8"],["1/8","3/8"],["0","1"]]}]},{"index":23,"solutions":[{"f":null,"lengths":["1","4/9","7/9","1/9","1/3"]}]},{"index":24,"solutions":[{"f":null,"lengths":["1","1/3","7/3","4/3","3"]}]},{"index":48,"solutions":[{"f":null,"lengths":["1","9/7","4/7","1/7","3/7"]}]},{"index":62,"solutions":[{"f":["-3","9","-6","1"],"lengths":[["1","0","0"],["3","0","0"],["6","-5","1"],["0","4","-1"],["0","1","0"]]}]},{"index":63,"solutions":[{"f":["5/16","-5/4","1"],"lengths":[["1","0"],["5/4","-1"],["-1/4","1"],["1","-1"],["0","1"]]}]},{"index":77,"solutions":[{"f":null,"lengths":["1","9","7","3","4"]}]},{"index":108,"solutions":[{"f":null,"lengths":["1","7/4","3/4","9/4","1/4"]}]},{"index":116,"solutions":[{"f":null,"lengths":["1","1/9","7/9","1/3","4/9"]}]},{"index":131,"solutions":[{"f":null,"lengths":["1","1/7","9/7","3/7","4/7"]}]},{"index":133,"solutions":[{"f":null,"lengths":["1","4/7","1/7","3/7","9/7"]}]},{"index":139,"solutions":[{"f":["-1","14","-41","40","-12","1"],"lengths":[["1","0","0","0","0"],["39/23","-137/23","154/23","-47/23","4/23"],["-9/23","205/23","-285/23","94/23","-8/23"],["-6/23","267/23","-420/23","147/23","-13/23"],["0","1","0","0","0"]]}]},{"index":145,"solutions":[{"f":null,"lengths":["1","7/3","3","1/3","4/3"]}]},{"index":146,"solutions":[{"f":null,"lengths":["1","7/4","3/4","9/4","1/4"]}]},{"index":147,"solutions":[{"f":null,"lengths":["1","7/9","4/9","1/3","1/9"]}]},{"index":157,"solutions":[{"f":null,"lengths":["1","4/9","7/9","1/9","1/3"]}]},{"index":189,"solutions":[{"f":null,"lengths":["1","1/4","7/4","3/4","9/4"]}]},{"index":191,"solutions":[{"f":null,"lengths":["1","1/3","7/9","4/9","1/9"]}]}];
const fourThin=four.map(ofRecord),fiveThin=five.map(ofRecord);
const circ=[7,11,12,13,14,15].flatMap(m=>(m===11||m===13?[false,true]:[false]).map(center=>{const v=circular(m,center);return {m,center,thinChordSteps:v.thin};}));
const sqrt3=Array.from({length:p},(_,x)=>x).find(x=>mod(x*x)===3);
const exceptional=profiles([2,1,2+sqrt3,2*(2+sqrt3)],p);
if(four.length!==14||five.length!==19||sqrt3!==149||exceptional[0].best!==0||exceptional[3].best!==0)throw Error('unexpected exceptional case');
console.log(JSON.stringify({prime:p,fourThin,fiveThin,circular:circ,exceptional},null,2));
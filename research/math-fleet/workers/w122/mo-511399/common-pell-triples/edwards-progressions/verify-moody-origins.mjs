import {readFileSync,readdirSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import path from 'node:path';
const here=path.dirname(fileURLToPath(import.meta.url));
function locate(dir,filename){for(const e of readdirSync(dir,{withFileTypes:true})){const p=path.join(dir,e.name);if(e.isFile()&&e.name===filename)return p;if(e.isDirectory()){const f=locate(p,filename);if(f)return f;}}}
const problem=path.resolve(here,'../..');
const src=locate(problem,'verify_generic_norm_cover.mjs');if(!src)throw Error('genericCover source missing');
const {genericCover}=await import(pathToFileURL(src));
const Z=BigInt,abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
function lcm(x,y){return x/gcd(x,y)*y}
function R(x,y=1n){if(!y)throw Error('infinity');if(y<0n){x=-x;y=-y}let d=gcd(x,y);return [x/d,y/d]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}function sub(a,b){return R(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}function div(a,b){return R(a[0]*b[1],a[1]*b[0])}function neg(a){return [-a[0],a[1]]}function cmp(a,b){let t=a[0]*b[1]-a[1]*b[0];return t<0n?-1:t>0n?1:0}function sq(a){return [a[0]*a[0],a[1]*a[1]]}
const zero=R(0n),one=R(1n);function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function groupEngine(es){
 const roots=es.map(BigInt),a2=-roots.reduce((x,y)=>x+y),a4=roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2],tors=[null,...roots.map(e=>[R(e),R(0n)])];
 function plus(P,Q){if(!P)return Q;if(!Q)return P;const[x,y]=P,[X,Y]=Q;let m;if(!cmp(x,X)){if(cmp(y,Y)||!y[0])return null;m=div(add(add(mul(R(3n),sq(x)),mul(R(2n*a2),x)),R(a4)),mul(R(2n),y));}else m=div(sub(y,Y),sub(x,X));const z=sub(sub(sub(sq(m),R(a2)),x),X);return[z,sub(mul(m,sub(x,z)),y)];}
 const inv=p=>p?[p[0],neg(p[1])]:p;
 const xy=p=>p?p.map(q=>q.join('/')).join(','):'O';
 function hh(P){if(!P)return[];let r=[];for(const e of roots){const q=sub(P[0],R(e));if(q[0]<0n||root(q[0])**2n!==q[0]||root(q[1])**2n!==q[1])return[];r.push(R(root(q[0]),root(q[1])));}const H=[];for(let id=0;id<8;id++){const [a,b,c]=r.map((v,i)=>id>>i&1?neg(v):v);if(cmp(mul(a,mul(b,c)),neg(P[1])))continue;const q=add(add(mul(a,b),mul(a,c)),mul(b,c)),x=add(P[0],q),y=sub(neg(P[1]),mul(q,add(a,add(b,c)))),Z=[x,y];if(xy(plus(Z,Z))!==xy(P))throw Error('half');H.push(Z);}return H;}
 const height=P=>P?Math.max(abs(P[0][0]).toString(2).length,P[0][1].toString(2).length):0;
 function known(gs,rad){const seen=new Set;const rows=gs.map(P=>{let q=null,w=[];for(let i=1;i<=rad;i++){q=plus(q,P);w.push(q);}return w;});
 function visit(P,start,rem){for(const t of tors){const q=plus(P,t);seen.add(q?q[0].join('/'):'O');}if(!rem)return;for(let i=start;i<gs.length;i++)for(let j=1;j<=rem;j++){visit(plus(P,rows[i][j-1]),i+1,rem-j);if(P)visit(plus(P,inv(rows[i][j-1])),i+1,rem-j);}}visit(null,0,rad);return seen;}
 function reduce(inputs){let gs=[],covered=known([],0),replaced=[],discarded=0;
 for(const P of inputs){if(!P||covered.has(P[0].join('/'))){discarded++;continue;}if(gs.length>=8)continue;gs.push(P);covered=known(gs,3);}
 for(let round=0;round<16&&gs.length;round++){let selected;const L=gs.length;
 for(let mask=1;mask<1<<L;mask++){let S=null,sel=[];for(let i=0;i<L;i++)if(mask>>i&1){S=plus(S,gs[i]);sel.push(i);}const pivot=sel.sort((i,j)=>height(gs[j])-height(gs[i]))[0];
 for(let t=0;t<4;t++){const p=plus(S,tors[t]);if(!p){selected={mask,t,pivot,half:null,gain:100000};break;}for(const H of hh(p)){const gain=height(gs[pivot])-height(H);
 if(gain>0&&(!selected||gain>selected.gain))selected={mask,t,pivot,half:H,gain};}}if(selected?.gain===100000)break;}
 if(!selected)break;const {mask,t,pivot,half,gain}=selected;replaced.push([mask,t,pivot,gain]);if(half)gs[pivot]=half;else gs.splice(pivot,1);
 }
 return{basis:gs.map(P=>P.map(q=>q.join('/'))),discarded,replaced};
 }
 return{plus,hh,known,reduce};}



function buildRationalPointPool(rootValues, coordinates, radius, extraCoordinates=[]) {
  const roots = rootValues.map(BigInt);
  const a2 = -roots.reduce((sum,x) => sum+x,0n);
  const a4 = roots[0]*roots[1]+roots[0]*roots[2]+roots[1]*roots[2];
  const a6 = -roots[0]*roots[1]*roots[2];
  const parse = value => {
    const parts = String(value).split('/').map(BigInt);
    if (parts.length<1 || parts.length>2) throw Error('Expected a rational coordinate');
    return R(parts[0],parts.length===1 ? 1n : parts[1]);
  };
  const curve = x => add(add(mul(sq(x),x),mul(R(a2),sq(x))),add(mul(R(a4),x),R(a6)));
  const generators = coordinates.map(point => point.map(parse));
  const extras = extraCoordinates.map(point => point.map(parse));
  for (const [x,y] of [...generators,...extras]) {
    if (cmp(sq(y),curve(x))) throw Error('Source point identity');
  }
  function plus(P,Q) {
    if (!P) return Q;
    if (!Q) return P;
    const [x,y] = P;
    const [u,v] = Q;
    let slope;
    if (!cmp(x,u)) {
      if (cmp(y,v) || !y[0]) return null;
      slope = div(add(add(mul(R(3n),sq(x)),mul(R(2n*a2),x)),R(a4)),mul(R(2n),y));
    } else {
      slope = div(sub(y,v),sub(x,u));
    }
    const z = sub(sub(sub(sq(slope),R(a2)),x),u);
    return [z,sub(mul(slope,sub(x,z)),y)];
  }
  const points = new Map();
  function record(P) {
    if (!P) return;
    const [x,y] = P;
    if (cmp(sq(y),curve(x))) throw Error('Generated point identity');
    points.set(String(x),x);
    for (let i=0; i<3; i++) {
      const e = R(roots[i]);
      const denominator = sub(x,e);
      if (!denominator[0]) continue;
      const product = R((roots[i]-roots[(i+1)%3])*(roots[i]-roots[(i+2)%3]));
      const translated = add(e,div(product,denominator));
      points.set(String(translated),translated);
    }
  }
  const multiples = generators.map(base => {
    const row = [null];
    for (let n=1; n<=radius; n++) row.push(plus(row[n-1],base));
    return row;
  });
  let words = 0;
  function visit(P,remaining,start) {
    if (P) { record(P); words++; }
    for (let i=start; i<generators.length; i++) {
      for (let n=1; n<=remaining; n++) {
        const Q = multiples[i][n];
        if (!Q) continue;
        visit(plus(P,Q),remaining-n,i+1);
        if (P) visit(plus(P,[Q[0],neg(Q[1])]),remaining-n,i+1);
      }
    }
  }
  for (const point of extras) record(point);
  visit(null,radius,0);
  const values = [...points.values()].sort(cmp);
  return {roots,values,words,generatorCount:generators.length,extraCount:extras.length};
}

function actualCharts(pool){
 const roots=pool.roots.slice().sort((a,b)=>a<b?-1:1);const e=roots[0],unit=gcd(roots[1]-e,roots[2]-e),p=(roots[1]-e)/unit,q=(roots[2]-e)/unit;
 const all=pool.values.map(([n,d])=>R(n-e*d,d*unit));const v=all.filter(([n,d])=>n>2n*q*d&&q*(q-p)*d*d<p*n);
 const rg=(a,b)=>R(gcd(a[0],b[0]),lcm(a[1],b[1]));const origins=new Map,hits=[],seen=new Set;let tests=0,candidates=0,max=0;
 for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++){
  const g=rg(v[i],v[j]),h=rg(sub(v[i],R(p)),sub(v[j],R(p))),ng=(g[0]-1n)/(q*g[1]),nh=(h[0]-1n)/((q-p)*h[1]);if(ng<1n||nh<1n)continue;candidates++;
  const use=ng<=nh,kmax=use?ng:nh,base=use?g:h,off=use?0n:p;if(kmax>10000000n)throw Error('pair quotient enumeration exceeds 10 million');for(let k=1n;k<=kmax;k++){tests++;const O=add(R(off),div(base,R(k))),key=O.join('/');if(seen.has(key))continue;seen.add(key);const [a,b]=O,dd=[a,a-p*b,a-q*b];if(dd[2]<=0n)throw Error('origin');const step=dd.reduce(lcm,1n),abc=dd.map(x=>step/x);const marks=[];
  for(const [n,d]of v){const f=n*b-a*d,t=d*step;if(f<=0n||f%t)continue;const x=f/t,y2=abc.reduce((s,c)=>s*(1n+c*x),1n),y=root(y2);if(y*y!==y2)continue;marks.push([String(x),String(y)]);}
  if(marks.length>=2){marks.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);hits.push({abc:abc.map(String),origin:key,marks});max=Math.max(max,marks.length);}
 }}
 return{candidates,tests,origins:seen.size,atLeastTwo:hits,max};
}function moodyParameters(Rad){
 const e=groupEngine([0n,70n,270n]),base=[R(1350n),R(43200n)],Gs=[[R(14n),R(448n)],[R(20n),R(500n)]],muls=Gs.map(g=>{let a=[null];for(let k=1;k<=Rad;k++)a.push(e.plus(g,a.at(-1)));return a;});
 const get=(j,i)=>i>=0?muls[j][i]:[muls[j][-i][0],neg(muls[j][-i][1])],out=new Map;
 for(let i=-Rad;i<=Rad;i++)for(let j=-(Rad-Math.abs(i));j<=Rad-Math.abs(i);j++){
 let Q=e.plus(get(0,i),get(1,j)),Z=e.plus(base,e.plus(Q,Q));if(!Z)continue;
 const [n,q]=Z[0],den=root(q);if(den*den!==q)throw Error('square denominator');const d=R(n+90n*q,1440n*q);if(!cmp(d,R(1n)))continue;
 const key=d.join('/');if(out.has(key))continue;
 const tau=[2,3,4].map(k=>{const X=R(1n,BigInt(k*k)),v=mul(X,mul(sub(X,R(1n)),sub(X,d)));if(v[0]<=0n||root(v[0])**2n!==v[0]||root(v[1])**2n!==v[1])throw Error('section');return[X,R(root(v[0]),root(v[1]))];});
 let L=120n*den,u=10n*(n+90n*q),v=L*L,g=gcd(u,v),f=1n;for(let k=2n;k*k<=g;k++)while(g%(k*k)===0n){g/=k*k;f*=k;}
 const a=R(L,f),a2=sq(a),a3=mul(a,a2),roots=[R(0n),a2,mul(a2,d)].sort(cmp).map(z=>{if(z[1]!==1n)throw Error('integral');return String(z[0]);});
 const points=tau.map(([x,y])=>[mul(a2,x),mul(a3,y)].map(z=>z.join('/')));out.set(key,{ij:[i,j],d:d.map(String),roots,points});
 }return [...out.values()].sort((a,b)=>a.d[0].length+a.d[1].length-b.d[0].length-b.d[1].length);
}function moodyMixedPairs(){
 const candidates=[],passed=[],rows=[],exceptional=[];
 const square=q=>q[0]>=0n&&root(q[0])**2n===q[0]&&root(q[1])**2n===q[1];
 for(const k of [2n,3n,4n])for(let j=2n;j<k*k;j++){const O=R(k*k,j),S=div(R(k*k-1n),sub(O,R(1n)));if(S[1]!==1n)continue;let G=gcd(j-1n,S[0]-1n);
 for(let x=1n;x<=G;x++)if(G%x===0n){
  const a=(j-1n)/x,b=(S[0]-1n)/x;rows.push([k,j,x,a,b,O.map(String)].map(u=>typeof u==='bigint'?String(u):u));const addC=c=>{if(c<=a||c===b)return;const d=div(R(c),mul(O,R(c-a)));if(cmp(d,R(1n,4n))<=0||cmp(d,R(1n))>=0)return;
    const W=div(R(3n),mul(O,sub(mul(R(4n),d),R(1n))));if(W[1]!==1n||W[0]<=1n||(W[0]-1n)%a)return;
    const y=(W[0]-1n)/a,tuple=[k,j,x,a,b,c,y].map(String);candidates.push(tuple);
    const ok=[2n,3n,4n].every(l=>square(div(sub(mul(R(l*l),d),R(1n)),R(l*l-1n))));
    if(ok&&[x,y].every(t=>square(R((1n+a*t)*(1n+b*t)*(1n+c*t)))))passed.push(tuple);
  };
  const diff=sub(R(4n),O);if(!diff[0]){exceptional.push([k,j,x,a,b].map(String));continue;}
  if(diff[0]<0n){const u=div(mul(R(a),O),neg(diff));for(let c=a+1n;c*u[1]<u[0];c++)addC(c);}
  else{for(let w=2n;w*diff[0]<3n*diff[1];w++){const C=div(mul(R(a),add(R(3n),mul(O,R(w)))),sub(R(3n),mul(diff,R(w))));if(C[1]===1n)addC(C[0]);}}
 }}
 return{rows,candidates,exceptional,passed};
}
function moodyResults(){const params=moodyParameters(5),proj=params.map(z=>{const digits=Math.max(...z.d.map(x=>x.length)),r=digits<12?12:digits<30?8:digits<70?5:3;
 const p=buildRationalPointPool(z.roots,z.points,r),k=actualCharts(p);return{parameter:z.d,radius:r,words:p.words,coords:p.values.length,tests:k.tests,actual:k.atLeastTwo};});return{mixed:moodyMixedPairs(),source:params,projection:proj};}

const data=moodyResults();data.fixed=[[16,21,48],[10,11,15]].map(abc=>genericCover(abc));
const saved=JSON.parse(readFileSync(path.join(here,'moody-origins.json'),'utf8'));
if(JSON.stringify(saved)!==JSON.stringify(data))throw Error('Moody evidence drift');
console.log(JSON.stringify({mixed:data.mixed.rows.length,smooth:data.source.length,wholeFibers:data.fixed.length}));

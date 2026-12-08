'use strict';
const A=require('./words.js'),G=require('../centered-square/affine-words.js'),F=require('../centered-square/full-seed.js'),M=require('./metric.js'),R=require('../four-six-ruler/double-real.js'),B=require('../four-six-ruler/observer-bank.js'),K=require('../centered-rectangle/radial-fields.js');
const pairs=[];for(let a=0;a<8;a++)for(let b=a;b<8;b++)pairs.push([a,b]);
const pairsN=pairs.length,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function chart(z){const {L,s}=z,rows=new Map(),flat=[];for(let r=0;r<8;r++)for(let h=0;h<2;h++)for(let i=0;i<pairsN;i++){
 const [a,b]=pairs[i],base=h?L[1]:L[0],q=G.canon(G.sub(G.add(L[a],L[b]),G.sc(G.add(L[r],base),2))),tag=[r,h,i];if(q.slice(1).every(v=>!v)){if(!q[0])flat.push(tag);continue;}
 const id=q.join();if(!rows.has(id))rows.set(id,{q:q.map(v=>{const n=Number(v);if(!Number.isSafeInteger(n)||Math.abs(n)>10000)throw Error('non-small line');return n;}),tags:[]});rows.get(id).tags.push(tag);}
 return {z,rows:[...rows.values()],flat};}
function words(tags,perp=false){const arms=Array.from({length:8},()=>[[],[]]);for(const [r,h,i] of tags)arms[r][h].push(pairs[i]);const out=[];let cap=0;for(let r=0;r<8;r++){
 let n=0;for(const p of arms[r][0])for(const q of arms[r][1])if(perp?p[0]!==p[1]&&q[0]!==q[1]:p[0]!==p[1]||q[0]!==q[1]){out.push({r,p:[p,q]});n+=perp?4:2;} cap+=Math.min(r<2?2:4,n);}return {out,cap};}
function lineForm(c,q){const cut=G.section(G.rref([q.map(BigInt)])),f=e=>B.P.nztrim(G.pull(e,cut));return M.form(c.z.L.map(f),cut.D*c.z.s.D,f(c.z.s.forms[0]),f(c.z.s.forms[1]));}
function linearCells(c,bank,st,rest){const g=words(c.flat,c.z.perp);if(g.cap>=12){st.planes++;rest.planes.push(c.index);}for(const row of c.rows){const z=words([...c.flat,...row.tags],c.z.perp);if(z.cap<12)continue;st.lines++;const Z=lineForm(c,row.q),ps=new Map(),persistent=[],ident=p=>p.every(k=>!k);if(!M.possible(Z,ident,p=>p.length>1||p[0]>0n))continue;for(const w of z.out){const norm=M.norms(Z,w);if(norm.some(p=>!p.length))persistent.push(w);for(const p of norm)if(p.length>1)ps.set(p.join(),p);}
 const count=Array(8).fill(0);for(const w of persistent)count[w.r]+=c.z.perp?4:2;if(count.reduce((a,x,i)=>a+Math.min(x,i<2?2:4),0)>=12){const sites=[];for(const w of persistent){const {L,D,T,C,H,metric}=Z,r=L[w.r],m=F.add(r,[D]),n=F.add(r,T),target=F.sc(F.mul(r,H),4n*D);
   for(const a of new Set(w.p[0]))for(const b of new Set(w.p[1])){const X=F.sub(m,L[a]),Y=F.sub(n,L[b]);if(ident(F.sub(F.sc(Y,D),F.mul(C,X)))||ident(F.sub(F.mul(T,X),F.mul(C,Y)))||!ident(F.sub(metric(X,Y),target)))continue;sites.push({X,Y});}}
  for(let i=0;i<sites.length;i++)for(let j=0;j<i;j++){const a=sites[i],b=sites[j],m=Z.metric(F.sub(a.X,b.X),F.sub(a.Y,b.Y)),ds=Z.L.map(p=>F.sub(m,F.sc(F.mul(p,Z.H),4n*Z.D)));if(!ds.some(ident))for(const p of ds)if(p.length>1)ps.set(p.join(),p);}
  const g=M.grade(Z,ident,()=>true);if(g.hit){st.wildLines++;rest.lines.push([c.index,row.q]);}}
 // The free parameter is one of t,b,e,f, hence never zero or one for a nondegenerate generic chart.
 for(const p of ps.values())for(const t of bank.roots(p)){st.lineRoots++;const f=K.field(t,bank),v=M.grade(Z,f.eq,f.pos);if(v.valid)st.lineValid++;st.lineMax=Math.max(st.lineMax,v.n);if(v.hit)rest.hits.push([c.index,row.q,p.map(String),t.I.map(String)]);}
 }}
function vertices(c,st,rest){const q=c.rows.map(v=>v.q),found=new Set(),f=c.z.s.forms.map(v=>v.map(Number)),s=Number(c.z.s.D),w=c.z.w,L=c.z.L.map(v=>v.map(Number));if(!Number.isSafeInteger(s)||s<1||s>10000)throw Error("large chart denominator");for(const p of [...f,...L])if(p.some(t=>!Number.isSafeInteger(t)||Math.abs(t)>10000))throw Error('large chart');
 for(let i=0;i<q.length;i++){const [a,b,d]=q[i];for(let j=0;j<i;j++){const [e,h,k]=q[j];let den=b*k-d*h;if(!den)continue;let x=d*e-a*k,y=a*h-b*e;const div=gcd(gcd(x,y),den)*(den<0?-1:1);x/=div;y/=div;den/=div;
 const id=[den,x,y].join();if(found.has(id))continue;found.add(id);const at=q=>q[0]*den+q[1]*x+q[2]*y,D=s*den,T=at(f[0]),C=at(f[1]);if(!(0<T&&T<D&&(C>0||c.z.perp&&C===0)))continue;
 const detPositive=Number.isSafeInteger(D*T)&&Number.isSafeInteger(C*C)?C*C<D*T:BigInt(C)*BigInt(C)<BigInt(D)*BigInt(T);if(!detPositive)continue;const kL=L.map(at);if(kL.some(v=>v<=0)||new Set(kL).size!==8)continue;st.posRoots++;
 // Cramer's rule and the affine evaluations above are small integers; assert the wider positivity checks too.
 if([D,T,C,...kL].some(v=>!Number.isSafeInteger(v)))throw Error('large rational vertex');
 const [[a1,a2],[b1,b2]]=w.p,md=D%101,mt=T%101,mc=C%101,mx=(kL[a1]-kL[a2])%101,my=(kL[b1]-kL[b2])%101;
 const norm=md*mt*mx*mx+md*md*my*my-16*md*(kL[w.r]%101)*(md*mt-mc*mc),cross=2*md*mc*mx*my;
 if((norm-cross)%101&&(norm+cross)%101)continue;
 const Z=M.form(kL.map(v=>[BigInt(v)]),BigInt(D),[BigInt(T)],[BigInt(C)]);if(!M.norms(Z,w).some(p=>!p.length))continue;st.normVertices++;const g=M.grade(Z,p=>p.every(v=>v===0n),p=>p[0]>0n);st.vertMax=Math.max(st.vertMax,g.n);if(g.hit)rest.hits.push([c.index,id]);}}
 st.vertices+=found.size;}
function run(start=0,end=start+20){const {out}=A.first(),bank=R.realBank(),rest={planes:[],lines:[],hits:[]},st={charts:0,planes:0,lines:0,wildLines:0,lineRoots:0,lineValid:0,lineMax:0,vertices:0,posRoots:0,normVertices:0,vertMax:0};for(let i=start;i<Math.min(end,out.length);i++){if(out[i].l.length!==2)continue;st.charts++;const c=chart(out[i]);c.index=i;linearCells(c,bank,st,rest);vertices(c,st,rest);}return {start,end:Math.min(end,out.length),st,rest};}
module.exports={chart,words,lineForm,linearCells,vertices,run};if(require.main===module)console.log(JSON.stringify(run(+process.argv[2]||0,+process.argv[3]||20)));

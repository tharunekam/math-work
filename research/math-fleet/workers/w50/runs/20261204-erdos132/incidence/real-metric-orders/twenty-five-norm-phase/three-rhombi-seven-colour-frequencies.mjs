// Pin frequency certificates for the unique nonmedian seven-hue and median six-hue families.
const palettes={
 nonmedian:[[3,0,1],[9,6,1],[1,2,1],[7,4,1],[9,-6,1],[7,-4,1],[1,-2,1]],
 median:[[3,-6,3],[9,0,3],[1,0,3],[7,-6,3],[3,6,3],[7,6,3]]
};
const Q=(x,y)=>x*x+x*y+y*y,add=(a,b,s=1)=>a.map((x,i)=>x+s*b[i]),mul=(a,s)=>a.map(x=>s*x),unit=[4,0,0];
const gcd=(x,y)=>y?gcd(y,x%y):Math.abs(x),can=a=>{const g=a.reduce((k,x)=>gcd(k,x),0)*(a.find(x=>x)<0?-1:1);return g?a.map(x=>x/g):a;};
const sq=([a,b],[c,d])=>[Q(a,c),2*a*b+a*d+b*c+2*c*d,Q(b,d)],mod=x=>(x%5+5)%5;
function roots(F){const [c,b,a]=can(F);if(!a)return b?[can([c,b,0])]:[];const d=b*b-4*a*c;if(!Number.isSafeInteger(d))throw Error('overflow');if(d<0)return [];const z=Math.floor(Math.sqrt(d));if(z*z!==d)return [can([c,b,a])];return [...new Map([can([b+z,2*a,0]),can([b-z,2*a,0])].map(k=>[k.join(),k])).values()];}
function generic(P){const points=[],exception=new Map(),check=f=>{for(const q of roots(f))if((q[2]||q[1])%5===0)exception.set(q.join(),q);};
 for(let i=0;i<P.length;i++)for(let j=0;j<P.length;j++)for(let k=0;k<P.length;k++){const a=P[i],b=P[j],c=P[k],u=add(add(a,unit),b,-1),v=add(add(a,unit),c,-1);if(u[2]||v[2])throw Error('quadratic pin coordinate');const X=add(mul(u,2),v,-1).slice(0,2),Y=add(mul(v,2),u,-1).slice(0,2),e=add(sq(X,Y),mul(a,36),-1);if(e.some(Boolean)){check(e);continue;}
 const fourth=add(add(add(b,c),a,-1),unit);points.push({X,Y,lab:[i,j,k],fourth:P.findIndex(z=>z.join()===fourth.join())});for(const z of P)check(add(fourth,z,-1));}
 for(let i=0;i<P.length;i++)for(let j=0;j<i;j++)check(add(P[i],P[j],-1));return {points,exception:[...exception.values()]};}
function locations(P,g,num,den,mark){const pts=[];
 if(!den){for(const v of g.points){if(mark==='R'&&v.fourth<0)continue;pts.push({x:v.X[0],y:v.Y[0],gx:mod(v.X[1]),gy:mod(v.Y[1]),sx:v.X[1],sy:v.Y[1],labels:mark==='R'?[...v.lab,v.fourth]:v.lab});}return {unit:12,pts};}
 const vals=P.map(([a,b,c])=>a*den*den+b*den*num+c*num*num),distinct=[...new Set(vals)];
 for(const a of distinct)for(const b of distinct)for(const c of distinct){const u=a+4*den*den-b,v=a+4*den*den-c,X=2*u-v,Y=2*v-u;
 if(Q(X,Y)!==36*den*den*a)continue;if(X%den||Y%den)throw Error('nonintegral lifted pin');
 const x=X/den,y=Y/den,t=vals.indexOf(b+c-a+4*den*den);if(mark==='R'&&t<0)continue;
 const lab=[a,b,c].map(z=>vals.indexOf(z));if(mark==='R')lab.push(t);pts.push({x,y,gx:mod(x),gy:mod(y),sx:0,sy:0,labels:lab});}
 return {unit:12*den,pts};}
function maxima(P,g,num,den){
 const res={};for(const mark of ['T','R']){const {unit,pts}=locations(P,g,num,den,mark),group=new Map();
 for(const x of pts){const k=[x.gx,x.gy].join();if(!group.has(k))group.set(k,[]);group.get(k).push(x);}
 for(const G of group.values()){if(new Set(G.map(v=>[v.sx,v.sy].join())).size!==1||G.length>12)throw Error('slopes or group size');
 for(let mask=1;mask<1<<G.length;mask++){const S=G.filter((_,i)=>mask>>i&1),ds=S.flatMap((v,i)=>S.slice(0,i).map(w=>Q(v.x-w.x,v.y-w.y))),n=S.length,h=ds.filter(x=>x===unit*unit).length,d=ds.filter(x=>x===3*unit*unit).length;
 const type=n===1?'1':n===2&&h===1?'S':n===3&&h===3?'T':n===3&&h===2&&d===1?'V':n===4&&h===5&&d===1?'R':null;if(!type)continue;
 const tally=Array(P.length).fill(0);for(const v of S)for(const j of v.labels)tally[j]++;
 const k=mark+type;res[k]??=Array(P.length).fill(0);res[k]=res[k].map((w,i)=>Math.max(w,tally[i]));
 }}}
 return res;
}
const report={};for(const [name,P] of Object.entries(palettes)){const g=generic(P);if(g.exception.some(q=>q[2]))throw Error('unhandled quadratic exception');
 const cases=[[0,0],...g.exception.flatMap(([c,b])=>Math.abs(c)<Math.abs(b)?[[-c*Math.sign(b),Math.abs(b)]]:[])];
 const checked=cases.map(([num,den])=>{const bounds=maxima(P,g,num,den),target=name==='median'?1:num<0?4:1;
 for(const [kind,values] of Object.entries(bounds)){const cap=name==='median'&&['RR','RV'].includes(kind)?2:1;if(values[target]>cap)throw Error('capacity '+name+kind);}
 return {num,den,target,bounds};});report[name]={genericPoints:g.points.length,exceptions:g.exception,cases:checked};}
console.log(JSON.stringify(report,null,2));

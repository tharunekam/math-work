'use strict';
function genericClosure(F,V,audit=()=>{}){
 const trim=a=>{while(a.length&&a.at(-1)===0n)a.pop();return a};
 const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
 const sc=(a,k)=>trim(a.map(x=>x*BigInt(k))),sub=(a,b)=>add(a,sc(b,-1)),mul=(a,b)=>{const z=Array(a.length+b.length).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return trim(z)};
 const gd=(a,b)=>b?gd(b,a%b):a<0n?-a:a, prim=a=>{if(!a.length)return [];let d=a.reduce(gd,0n);if(a.at(-1)<0n)d=-d;return a.map(x=>x/d);}, key=a=>a.join(','), same=(a,b)=>key(a)===key(b);
 const gcd=(a,b)=>{a=prim(a);b=prim(b);while(b.length){while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1);a=prim(sub(sc(a,b.at(-1)),Array(h).fill(0n).concat(sc(b,c))));}[a,b]=[b,a];}return a;};
 const quo=(a,b)=>{if(!b.length)throw Error('zero divisor');const z=Array(Math.max(0,a.length-b.length+1)).fill(0n);while(a.length>=b.length){const h=a.length-b.length,c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('nonintegral quotient');z[h]=c;a=sub(a,Array(h).fill(0n).concat(sc(b,c)));}if(a.length)throw Error('inexact quotient');return prim(z);};
 const sf=a=>a.length<=1?a:quo(prim(a),gcd(a,a.slice(1).map((v,i)=>v*BigInt(i+1))));
 const unique=v=>[...new Map(v.filter(a=>a.length>1).map(a=>[key(a),a])).values()];
 function restrict(L,eqs){if(eqs.some(a=>!a.length))return L;const eq=unique(eqs.map(sf));if(L===null)return eq;return unique(L.flatMap(f=>eq.map(g=>gcd(f,g))));}
 function exclude(L,bad){if(!bad.length)return [];if(L===null)return null;return unique(L.map(f=>quo(f,gcd(f,bad))));}


 const to=p=>p.map(BigInt),Q=to(V.Q),K=V.K.map(to),P=V.P.map(q=>q.map(to)),N=(x,y)=>add(add(mul(x,x),mul(x,y)),mul(y,y)),norm=p=>N(p[0],p[1]);
 const one=[1n],bad=[Q,...K];for(let i=0;i<5;i++)for(let j=0;j<i;j++)bad.push(sub(K[i],K[j]));const badAll=sf(bad.reduce(mul,one));
 const polys=new Map();function keep(f){if(!f.length)return false;const a=sf(prim(f));if(a.length<=1)return true;const v=quo(a,gcd(a,badAll));if(v.length>1)polys.set(key(v),v);return true;}
 const rat=(n,d=one)=>({n,d}),diff=(a,b)=>sub(mul(a.n,b.d),mul(b.n,a.d)),rK=K.map(v=>rat(sc(mul(Q,v),9)));
 const dirs=(p,q)=>{const a=sub(q[0],p[0]),b=sub(q[1],p[1]);return [add(sc(a,2),b),add(a,sc(b,2)),sub(norm(q),norm(p))];};
 const Z=[];
 for(const row of V.stars){if(row.p){keep(to(row.p));continue;}
  const word=row.word.split('').map(Number),incl=word.map((v,i)=>v===5?i:-1).filter(i=>i>=0),pins=(incl.length>=3?incl:word.map((v,i)=>v!==5?i:-1).filter(i=>i>=0));
  let site=null;
  for(let ii=0;ii<pins.length-2&&!site;ii++)for(let jj=ii+1;jj<pins.length-1&&!site;jj++)for(let kk=jj+1;kk<pins.length&&!site;kk++){
    const i=pins[ii],j=pins[jj],k=pins[kk],[a,b,u]=dirs(P[i],P[j]),[c,e,v]=dirs(P[i],P[k]),det=sub(mul(a,e),mul(b,c));if(!det.length)continue;
    const du=incl.length>=3?u:add(u,sub(rK[word[i]].n,rK[word[j]].n)),dv=incl.length>=3?v:add(v,sub(rK[word[i]].n,rK[word[k]].n));
    site={pins:[i,j,k],X:sub(mul(du,e),mul(b,dv)),Y:sub(mul(a,dv),mul(c,du)),D:det,D2:mul(det,det),word};
  }
  if(!site){if(incl.length>=3){audit({word:row.word,status:'collinear-common-centers'});continue;}throw Error('five old collinear '+F.idx);}
  keep(site.D);const values=P.map(v=>rat(N(sub(site.X,mul(site.D,v[0])),sub(site.Y,mul(site.D,v[1]))),site.D2));
  const fresh=incl.length?values[incl[0]]:null;let bad=false;
  for(let i=0;i<7;i++)if(keep(diff(values[i],word[i]===5?fresh:rK[word[i]])))bad=true;
  if(bad){audit({word:row.word,status:'inconsistent-spokes',site,values});continue;}
  if(fresh&&(!fresh.n.length||rK.some(k=>!diff(k,fresh).length))){audit({word:row.word,status:'sixth-hue-degenerate',site,values});continue;}
  site.fresh=fresh;Z.push(site);audit({word:row.word,status:fresh?"measured-candidate":"old-candidate",site,values});
 }
 const invisible=Z.map((w,i)=>w.fresh?-1:i).filter(i=>i>=0);if(invisible.length>=5)throw Error('unmeasured generic D');
 const groups=[];for(let i=0;i<Z.length;i++){const f=Z[i].fresh;if(!f)continue;let t=groups.find(v=>!diff(v.D,f).length);if(!t){t={D:f,sites:[]};groups.push(t);}t.sites.push(i);}
 for(let i=0;i<groups.length;i++)for(let j=0;j<i;j++)keep(diff(groups[i].D,groups[j].D));
 function length(a,b){const den=mul(a.D,b.D);return rat(N(sub(mul(a.X,b.D),mul(b.X,a.D)),sub(mul(a.Y,b.D),mul(b.Y,a.D))),mul(den,den));}
 const base=Array(6).fill(0);for(const c of F.word)base[Number(c)]++;
 let total=0;
 for(const g of groups){const sites=[...invisible,...g.sites],colors=[...rK,g.D];
  if(sites.length<5)continue;
  const E=sites.map((v,i)=>sites.slice(0,i).map(w=>{const d=length(Z[v],Z[w]);let idx=-1;for(let j=0;j<6;j++){const p=diff(d,colors[j]);if(p.length)keep(p);else idx=j;}return idx;}));
  function visit(sel,start,cnt){if(sel.length===5){total++;return;}
   for(let i=start;i<=sites.length-5+sel.length;i++){const cc=cnt.slice();for(const h of Z[sites[i]].word)cc[h]++;let ok=true;for(const j of sel){const h=E[i][j];if(h<0){ok=false;break;}cc[h]++;}if(ok&&cc.every(n=>n<=15))visit([...sel,i],i+1,cc);}
  }
  visit([],0,base);
 }
 if(total)throw Error('generic capped extension');
 return {idx:F.idx,viableGenericStars:Z.length,allOld:invisible.length,diameterGroups:groups.map(x=>x.sites.length),genericCappedLeaves:total,exceptional:[...polys.values()].map(q=>q.map(String))};
}

module.exports=genericClosure;
if(require.main===module){
const fs=require('node:fs'),path=require('node:path');const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const F=read('seven-five-family-conics.json'),V=read('seven-five-conic-stars.json').filter(v=>!v.verticalEmpty&&!v.vertical);
console.log(JSON.stringify(F.map((f,i)=>genericClosure(f,V[i]))));
}

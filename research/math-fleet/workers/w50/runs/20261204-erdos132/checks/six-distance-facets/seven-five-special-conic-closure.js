'use strict';
function specialRoots(F,V,certificate,boxedGrade){
 const S=1n<<256n,domain=10000000000n,abs=a=>a<0n?-a:a,g=(a,b)=>b?g(b,a%b):abs(a),sg=a=>a<0n?-1n:a>0n?1n:0n;
 const tr=a=>{while(a.length&&!a.at(-1))a.pop();return a;},pr=(a,lead=false)=>{tr(a);if(!a.length)return a;const d=a.reduce(g,0n)*(lead?sg(a.at(-1)):1n);return a.map(x=>x/d);};
 function rem(a,b){while(a.length>=b.length){const k=a.length-b.length,c=a.at(-1),l=b.at(-1);a=pr(a.map((x,i)=>abs(l)*x-(i>=k?sg(l)*c*b[i-k]:0n)));}return a;}
 function gcd(a,b){while(b.length)[a,b]=[b,rem(a,b)];return pr(a,true);}
 function division(a,b){const q=Array(a.length-b.length+1).fill(0n);while(a.length>=b.length){const k=a.length-b.length,c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('division');q[k]=c;a=tr(a.map((x,i)=>x-(i>=k?c*b[i-k]:0n)));}if(a.length)throw Error('remainder');return pr(q,true);}
 const same=(a,b)=>a.join()===b.join(),parts=[];
 for(let a of certificate.exceptional.map(p=>p.map(BigInt))){for(let j=0;j<parts.length&&a.length>1;j++){const b=parts[j],d=gcd(a,b);if(d.length<=1)continue;a=division(a,d);if(!same(d,b)){parts[j]=d;parts.push(division(b,d));}}if(a.length>1)parts.push(a);}
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,fl=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,ce=(a,b)=>-fl(-a,b);
 const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],sc=(a,c)=>c>=0n?[a[0]*c,a[1]*c]:[a[1]*c,a[0]*c],point=x=>[x*S,x*S];
 function times(a,b){const t=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(t.reduce(min),S),ce(t.reduce(max),S)];}
 function div(a,b){if(b[1]<0n)return div(sc(a,-1n),sc(b,-1n));if(b[0]<=0n)throw Error('pole at isolating interval');const terms=[a[0],a[1]].flatMap(n=>[b[0],b[1]].map(d=>[fl(n*S,d),ce(n*S,d)]));return [terms.map(t=>t[0]).reduce(min),terms.map(t=>t[1]).reduce(max)];}
 function value(p,x){let y=0n,w=1n;for(let j=p.length-1;j>=0;j--){y=y*x+w*p[j];w*=S;}return y;}
 function at(p,x){let a=point(0n);for(let j=p.length-1;j>=0;j--)a=plus(times(a,x),point(p[j]));return a;}
 function isqrt(n){let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)>>1n;if(b>=a){if(a*a>n||(a+1n)*(a+1n)<=n)throw Error('isqrt');return a;}a=b;}}
 const rt=isqrt(3n*S*S),sqrt3=[rt,rt+1n],Q=V.Q.map(BigInt),P=V.P.map(p=>p.map(f=>f.map(BigInt))),out=[];
 for(const f of parts){const seq=[f,f.slice(1).map((v,i)=>v*BigInt(i+1))];for(;;){const d=rem(seq.at(-2),seq.at(-1)).map(v=>-v);if(!d.length)break;seq.push(d);}
  const changes=x=>{let n=0,h=0n;for(const s of seq){const m=sg(value(s,x));if(m){if(h&&m!==h)n++;h=m;}}return n;},bound=2n+f.map(v=>abs(v)).reduce(max)/abs(f.at(-1));
  const roots=[];function refine(l,h,vl,vh){if(vl===vh)return;if(vl-vh===1&&value(f,h)===0n){roots.push([h,h]);return;}if(h-l<=1n){if(vl-vh!==1)throw Error('tightly clustered roots');roots.push([l,h]);return;}const m=(l+h)>>1n,vm=changes(m);refine(l,m,vl,vm);refine(m,h,vm,vh);}
  refine(-bound*S,bound*S,changes(-bound*S),changes(bound*S));
  for(const [index,t] of roots.entries()){
   const Z=sc(at(Q,t),6n);
   const box=P.map(p=>{const x=at(p[0],t),y=at(p[1],t);return [div(plus(sc(x,2n),y),Z),div(times(sqrt3,y),Z)].map(v=>{const center=fl((v[0]+v[1])*domain+S,2n*S);
       if((center-3n)*S>v[0]*domain||v[1]*domain>(center+3n)*S)throw Error('coordinate enclosure insufficient');return String(center);});});
   const grade=boxedGrade({i:out.length,pat:F.idx,hues:F.word,xy:box});out.push({factor:f.map(String),root:index,t:t.map(String),xy:box,stars:grade.stars,searchNodes:grade.nodes,capped:grade.cappedFormalLeaves});
  }
 }
 return {idx:F.idx,coprimeParameterFactors:parts.length,rootScale:String(S),roots:out};
}
const fs=require('node:fs'),path=require('node:path'),boxedGrade=require('./seven-rigid-box-extensions.js');
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const F=read('seven-five-family-conics.json'),V=read('seven-five-conic-stars.json').filter(v=>!v.verticalEmpty&&!v.vertical),C=read('seven-five-generic-conic-closure.json');
const result=F.map((f,i)=>specialRoots(f,V[i],C[i],boxedGrade));
if(result.some(r=>r.roots.some(t=>t.capped)))throw Error('capped special value');
console.log(JSON.stringify(result));

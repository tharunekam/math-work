'use strict';
function gradeEliminants(word,polys,boxedGrade,idx){
 const S=1n<<256n,domain=10000000000n,abs=a=>a<0n?-a:a,g=(a,b)=>b?g(b,a%b):abs(a),sg=a=>a<0n?-1n:a>0n?1n:0n;
 const tr=a=>{while(a.length&&!a.at(-1))a.pop();return a;},pr=(a,lead=false)=>{tr(a);if(!a.length)return a;const d=a.reduce(g,0n)*(lead?sg(a.at(-1)):1n);return a.map(x=>x/d);};
 function rem(a,b){while(a.length>=b.length){const k=a.length-b.length,c=a.at(-1),l=b.at(-1);a=pr(a.map((x,i)=>abs(l)*x-(i>=k?sg(l)*c*b[i-k]:0n)));}return a;}
 function gcd(a,b){while(b.length)[a,b]=[b,rem(a,b)];return pr(a,true);}
 function division(a,b){const q=Array(a.length-b.length+1).fill(0n);while(a.length>=b.length){const k=a.length-b.length,c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('division');q[k]=c;a=tr(a.map((x,i)=>x-(i>=k?c*b[i-k]:0n)));}if(a.length)throw Error('remainder');return pr(q,true);}

 const P=polys.map(q=>{let f=pr(q.map(BigInt),true);if(f.length<=1)return f;f=division(f,gcd(f,f.slice(1).map((v,i)=>v*BigInt(i+1))));return division(f,gcd(f,[0n,-1n,1n]));});
 if(P.some(f=>f.length<=1))return {idx,tuples:0,boxes:[],searchNodes:0,capped:0};
 const same=(a,b)=>a.join()===b.join(),parts=[];
 for(let a of P){for(let j=0;j<parts.length&&a.length>1;j++){const b=parts[j],d=gcd(a,b);if(d.length<=1)continue;a=division(a,d);if(!same(d,b)){parts[j]=d;parts.push(division(b,d));}}if(a.length>1)parts.push(a);}
 const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,fl=(a,b)=>a<0n?-((-a+b-1n)/b):a/b,ce=(a,b)=>-fl(-a,b);
 const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],sc=(a,c)=>c>=0n?[a[0]*c,a[1]*c]:[a[1]*c,a[0]*c],point=x=>[x*S,x*S];
 function times(a,b){const t=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [fl(t.reduce(min),S),ce(t.reduce(max),S)];}
 function div(a,b){if(b[1]<0n)return div(sc(a,-1n),sc(b,-1n));if(b[0]<=0n)throw Error('pole at isolating interval');const terms=[a[0],a[1]].flatMap(n=>[b[0],b[1]].map(d=>[fl(n*S,d),ce(n*S,d)]));return [terms.map(t=>t[0]).reduce(min),terms.map(t=>t[1]).reduce(max)];}
 function value(p,x){let y=0n,w=1n;for(let j=p.length-1;j>=0;j--){y=y*x+w*p[j];w*=S;}return y;}
 function at(p,x){let a=point(0n);for(let j=p.length-1;j>=0;j--)a=plus(times(a,x),point(p[j]));return a;}
 function isqrt(n){if(!n)return 0n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const b=(a+n/a)>>1n;if(b>=a){if(a*a>n||(a+1n)*(a+1n)<=n)throw Error('isqrt');return a;}a=b;}}

 const all=[];
 for(const f of parts){const seq=[f,f.slice(1).map((v,i)=>v*BigInt(i+1))];for(;;){const d=rem(seq.at(-2),seq.at(-1)).map(v=>-v);if(!d.length)break;seq.push(d);}
  const changes=x=>{let n=0,h=0n;for(const s of seq){const m=sg(value(s,x));if(m){if(h&&m!==h)n++;h=m;}}return n;},bound=2n+f.map(v=>abs(v)).reduce(max)/abs(f.at(-1));
  const roots=[];function refine(l,h,vl,vh){if(vl===vh)return;if(vl-vh===1&&value(f,h)===0n){roots.push([h,h]);return;}if(h-l<=1n){if(vl-vh!==1)throw Error('tightly clustered roots');roots.push([l,h]);return;}const m=(l+h)>>1n,vm=changes(m);refine(l,m,vl,vm);refine(m,h,vm,vh);}
  refine(-bound*S,bound*S,changes(-bound*S),changes(bound*S));

  for(const v of roots){if(v[1]<=0n)continue;if(v[0]<=0n||v[0]<=S&&S<=v[1])throw Error('boundary root needs higher precision');all.push({v,f,members:P.map(p=>gcd(f,p).length===f.length)});}
 }
 const W=Array.from({length:7},()=>Array(7).fill(-1));let pos=0;for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)W[i][j]=W[j][i]=Number(word[pos++]);
 const sub=(a,b)=>plus(a,sc(b,-1n)),sq=a=>[a[0]<=0n&&a[1]>=0n?0n:fl(min(a[0]*a[0],a[1]*a[1]),S),ce(max(a[0]*a[0],a[1]*a[1]),S)],half=a=>[fl(a[0],2n),ce(a[1],2n)],rt=a=>[isqrt(max(0n,a[0])*S),isqrt(max(0n,a[1])*S)+1n],boxes=[];
 let tuples=0,nodes=0,capped=0;
 function project(selected){tuples++;const K=[point(1n),...selected.map(i=>all[i].v)],d=(i,j)=>i===j?point(0n):K[W[i][j]];
    const X=Array.from({length:7},(_,i)=>half(sub(plus(d(0,i),K[0]),d(1,i)))),h=X.map((x,i)=>sub(d(0,i),sq(x)));if(h.some(q=>q[1]<0n))return;
    const pivot=h.map(q=>q[0]).reduce((k,v,i)=>h[k][0]>=v?k:i,0);let Y;
    if(h[pivot][0]>0n){const bottom=rt(h[pivot]);Y=X.map((x,i)=>div(sub(half(sub(plus(d(0,pivot),d(0,i)),d(i,pivot))),times(X[pivot],x)),bottom));}
    else Y=h.map(y=>{const z=rt(y)[1];return [-z,z];});
    for(let i=0;i<7;i++)for(let j=0;j<i;j++){const a=plus(sq(sub(X[i],X[j])),sq(sub(Y[i],Y[j]))),b=d(i,j);if(a[0]>b[1]||b[0]>a[1])return;}
    const xy=X.map((x,i)=>[x,Y[i]].map(v=>{const center=fl((v[0]+v[1])*domain+S,2n*S);if((center-3n)*S>v[0]*domain||v[1]*domain>(center+3n)*S)throw Error('no coordinate enclosure');return String(center);}));
    const grade=boxedGrade({pat:idx,i:boxes.length,hues:word,xy});nodes+=grade.nodes;capped+=grade.cappedFormalLeaves;boxes.push({selected:selected.map(i=>({factor:all[i].f.map(String),interval:all[i].v.map(String)})),xy,stars:grade.stars,searchNodes:grade.nodes,capped:grade.cappedFormalLeaves});
 }
 function choose(s){if(s.length===P.length){project(s);return;}for(let i=0;i<all.length;i++)if(all[i].members[s.length]&&!s.includes(i))choose([...s,i]);}
 choose([]);return {idx,tuples,boxes,searchNodes:nodes,capped};
}
module.exports=gradeEliminants;

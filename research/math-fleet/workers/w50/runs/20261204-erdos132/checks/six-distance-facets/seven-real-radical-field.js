function exactRadicals(m) {
  const polynomials={4:[0,1],8:[-2,0,1],12:[-3,0,1],20:[5,0,-5,0,1],
    28:[-7,0,14,0,-7,0,1],36:[-3,0,9,0,-6,0,1]};
  const mod=polynomials[m].map(BigInt),deg=mod.length-1;
  const abs=a=>a<0n?-a:a;
  function gcd(a,b){a=abs(a);b=abs(b);while(b!==0n)[a,b]=[b,a%b];return a;}
  function elem(p,d=1n){
    if(!d)throw Error("zero denominator");p=p.slice();while(p.length<deg)p.push(0n);
    for(let i=p.length-1;i>=deg;i--){const t=p[i];if(t)for(let j=0;j<deg;j++)p[i-deg+j]-=t*mod[j];}
    p.length=deg;let g=abs(d);for(const a of p)if(g!==1n)g=gcd(g,a);
    if(d<0n)g=-g;
    if(!g)throw Error("zero denominator");
    if(g!==1n){p=p.map(a=>a/g);d/=g;}return {p,d,key:d+":"+p.join(",")};
  }
  const ints=new Map();
  function integer(i){i=BigInt(i);if(!ints.has(i))ints.set(i,elem([i]));return ints.get(i);}
  const zero=integer(0),one=integer(1);
  function add(a,b){if(a===zero)return b;if(b===zero)return a;return elem(a.p.map((v,i)=>v*b.d+b.p[i]*a.d),a.d*b.d);}
  function sub(a,b){if(a.key===b.key)return zero;return elem(a.p.map((v,i)=>v*b.d-b.p[i]*a.d),a.d*b.d);}
  function mul(a,b){const p=Array(2*deg-1).fill(0n);for(let i=0;i<deg;i++)if(a.p[i])for(let j=0;j<deg;j++)if(b.p[j])p[i+j]+=a.p[i]*b.p[j];return elem(p,a.d*b.d);}
  function scalar(a,num,den=1){return elem(a.p.map(v=>v*BigInt(num)),a.d*BigInt(den));}
  const inverses=new Map();
  function inverse(x){
    if(inverses.has(x.key))return inverses.get(x.key);
    if(x.key===zero.key)throw Error("dividing by zero");
    let cols=Array.from({length:deg},(_,j)=>mul(x,elem(Array(j).fill(0n).concat(1n))));
    let a=Array.from({length:deg},(_,i)=>[...cols.map(c=>c.p[i]*(x.d/c.d)),i===0?x.d:0n]);
    for(let i=0;i<deg;i++){
      let p=i;while(p<deg&&!a[p][i])p++;if(p===deg)throw Error("singular cyclotomic element");
      [a[i],a[p]]=[a[p],a[i]];
      for(let j=0;j<deg;j++)if(j!==i&&a[j][i]){
        let u=a[i][i],v=a[j][i],g=gcd(u,v);u/=g;v/=g;
        a[j]=a[j].map((c,k)=>u*c-v*a[i][k]);let h=a[j].reduce(gcd,0n);if(h>1n)a[j]=a[j].map(c=>c/h);
      }
    }
    let den=a.reduce((d,row,i)=>d*abs(row[i])/gcd(d,row[i]),1n);
    let out=elem(a.map((r,i)=>r[deg]*(den/r[i])),den);
    if(mul(x,out).key!==one.key)throw Error("inverse failed");
    inverses.set(x.key,out);return out;
  }

  const floor=(x,y)=>x<0n?-((-x+y-1n)/y):x/y,ceil=(x,y)=>-floor(-x,y);
  const min=(x,y)=>x<y?x:y,max=(x,y)=>x>y?x:y;
  function root(x){if(x<0n)throw Error('negative radicand');if(!x)return 0n;let a=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){let b=(a+x/a)>>1n;if(b>=a)return a;a=b;}}
  function intervals(bits){
    const S=1n<<BigInt(bits),point=x=>[x*S,x*S];
    const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],times=(a,b)=>{const t=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [floor(t.reduce(min),S),ceil(t.reduce(max),S)];};
    const rt=a=>[root(max(0n,a[0])*S),root(max(0n,a[1])*S)+1n];
    const poly=(p,x)=>{let v=0n,w=1n;for(let i=p.length-1;i>=0;i--){v=v*x+p[i]*w;w*=S;}return v;};
    let lo=0n,hi=0n;
    if(m!==4){const hundred={8:141,12:173,20:190,28:194,36:196}[m];lo=floor(BigInt(hundred)*S,100n);hi=2n*S;
      if(poly(mod,lo)>=0n||poly(mod,hi)<=0n)throw Error('root bracket');
      for(let p=mod;p.length>1;){p=p.slice(1).map((v,i)=>BigInt(i+1)*v);if(poly(p,lo)<=0n)throw Error('not a monotone upper root interval');}
      while(hi-lo>1n){const z=(hi+lo)>>1n;if(poly(mod,z)>0n)hi=z;else lo=z;}}
    const cache=new Map();
    function enclose(a){if(cache.has(a.key))return cache.get(a.key);let v=[0n,0n];for(let i=deg-1;i>=0;i--)v=plus(times(v,[lo,hi]),point(a.p[i]));v=[floor(v[0],a.d),ceil(v[1],a.d)];cache.set(a.key,v);return v;}
    return {plus,times,rt,enclose,S};
  }
  const initial=intervals(128),rada=[],radIds=new Map(),roots=[];
  const from=a=>a.key===zero.key?new Map():new Map([['',a]]);
  function put(M,k,v){if(v.key===zero.key)return;const b=M.has(k)?add(M.get(k),v):v;if(b.key===zero.key)M.delete(k);else M.set(k,b);}
  const inc=(A,B)=>{const M=new Map(A);for(const [k,v]of B)put(M,k,v);return M;},neg=A=>new Map([...A].map(([k,v])=>[k,scalar(v,-1)])),dec=(a,b)=>inc(a,neg(b));
  const idList=k=>k?k.split(',').map(Number):[];
  const basisCache=new Map();
  function prod(A,B){const M=new Map();for(const [k,a]of A)for(const [l,b]of B){let key=k<l?k+'|'+l:l+'|'+k,p=basisCache.get(key);if(!p){const u=new Set(idList(k));let f=one;for(const i of idList(l)){if(u.delete(i))f=mul(f,rada[i]);else u.add(i);}p=[[...u].sort((i,j)=>i-j).join(','),f];basisCache.set(key,p);}put(M,p[0],mul(mul(a,b),p[1]));}return M;}
  function isolate(M,iv=initial){let v=[0n,0n];for(const [k,c]of M){let a=iv.enclose(c);for(const i of idList(k)){const rt=iv===initial?roots[i]:iv.rt(iv.enclose(rada[i]));a=iv.times(a,rt);}v=iv.plus(v,a);}return v;}
  const guess=a=>a[0]>0n?1:a[1]<0n?-1:0;
  function sign(M){
    if(!M.size)return 0;let z=guess(isolate(M));if(z)return z;
    const ids=[...new Set([...M.keys()].flatMap(idList))];if(!ids.length){for(let bits=256;;bits*=2){z=guess(isolate(M,intervals(bits)));if(z)return z;}}
    const i=Math.max(...ids),A=new Map(),B=new Map();
    for(const [k,v]of M){const p=idList(k);if(p.at(-1)===i)B.set(p.slice(0,-1).join(','),v);else A.set(k,v);}
    const sa=sign(A),sb=sign(B);if(!sa)return sb;if(!sb||sa===sb)return sa;
    return sa*sign(dec(prod(A,A),prod(from(rada[i]),prod(B,B))));
  }
  function sqrt(a){let j=radIds.get(a.key);if(j===undefined){const h=sign(from(a));if(h<0)throw Error('square root of negative');if(!h)return new Map();j=rada.length;rada.push(a);roots.push(initial.rt(initial.enclose(a)));radIds.set(a.key,j);}return new Map([[String(j),one]]);}
  function parse(s){const [d,p]=s.split(':');return elem(p.split(',').map(BigInt),BigInt(d));}
  return {zero,one,integer,add,sub,mul,scalar,inverse,from,inc,dec,prod,neg,sqrt,sign,isolate,parse,initial};
}
module.exports=exactRadicals;

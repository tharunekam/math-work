function realAlgebraicBoxes(f,poly,bits=224){
 const S=1n<<BigInt(bits),c=n=>[BigInt(n)*S,BigInt(n)*S],min=v=>v.reduce((a,b)=>a<b?a:b),max=v=>v.reduce((a,b)=>a>b?a:b),floor=(n,d)=>d<0n?floor(-n,-d):n>=0n?n/d:-((-n+d-1n)/d),ceil=(n,d)=>-floor(-n,d),add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>{const v=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [floor(min(v),S),ceil(max(v),S)];},inv=a=>{if(a[0]<=0n&&a[1]>=0n)throw Error('ambiguous denominator');return [floor(S*S,a[1]),ceil(S*S,a[0])];},div=(a,b)=>mul(a,inv(b)),overlap=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
 function rootInt(n){if(!n)return 0n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
 function sqrt(a){if(a[1]<0n)throw Error('negative');return [rootInt(max([0n,a[0]])*S),rootInt(a[1]*S)+1n];}
 const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a),prim=a=>{const d=a.reduce(gcd,0n);return d>1n?a.map(x=>x/d):a;};
 function rem(f,g){let a=f.slice();while(a.length>=g.length){const y=g.at(-1),n=a.length-g.length,k=a.at(-1)*(y>0n?1n:-1n);a=prim(poly.sub(a.map(z=>z*abs(y)),Array(n).fill(0n).concat(g.map(z=>z*k))));}return a;}
 function sturm(g){if(g.length<=1)return [];const tab=[g,g.slice(1).map((x,i)=>x*BigInt(i+1))];while(tab.at(-1).length){const r=rem(tab.at(-2),tab.at(-1));if(!r.length)break;tab.push(r.map(n=>-n));}return tab;}
 const evalScaled=(g,x)=>{let a=0n,b=1n;for(let i=g.length-1;i>=0;i--){a=a*x+g[i]*b;b*=S;}return a;};
 const variation=(tab,x)=>{let n=0,last=0;for(const g of tab){const v=evalScaled(g,x),s=v>0n?1:v<0n?-1:0;if(s&&last&&s!==last)n++;if(s)last=s;}return n;};
 const ts=sturm(f),boxes=[],end=(3n+max(f.map(abs))/abs(f.at(-1)))*S;
 function cut(a,b,va,vb){if(va===vb)return;if(b-a<=1n){if(va-vb!==1)throw Error('unseparated roots');boxes.push([a,b]);return;}const m=(a+b)>>1n,vm=variation(ts,m);cut(a,m,va,vm);cut(m,b,vm,vb);}
 cut(-end,end,variation(ts,-end),variation(ts,end));
 function field(t){const cache=new Map(),signs=new Map();
 function at(g){let z=c(0);for(let i=g.length-1;i>=0;i--)z=add(mul(z,t),c(g[i]));return z;}
 function sign(g){const k=g.join(',');if(signs.has(k))return signs.get(k);let p=g.length>=f.length?rem(g,f):g;const v=at(p);let s=v[0]>0n?1:v[1]<0n?-1:0;if(s===0&&p.length){const d=poly.gcd(p,f),tab=sturm(d);if(variation(tab,t[0])===variation(tab,t[1])){const tp=sturm(p);if(variation(tp,t[0])!==variation(tp,t[1]))throw Error('precision insufficient for sign');const v=evalScaled(p,t[1]);s=v>0n?1:v<0n?-1:0;if(!s)throw Error('unresolved endpoint sign');}}signs.set(k,s);return s;}
 return {at,sign,t};}
 return {c,add,sub,mul,div,neg,inv,sqrt,overlap,field,boxes,S};
}

module.exports={realAlgebraicBoxes};

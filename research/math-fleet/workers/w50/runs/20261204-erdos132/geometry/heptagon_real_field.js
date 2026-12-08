function seventhRealField(){
 const I=n=>[BigInt(n),0n,0n], h=[0n,1n,0n], O=I(0), one=I(1), zero=a=>!a[0]&&!a[1]&&!a[2],add=(a,b)=>a.map((x,i)=>x+b[i]),sc=(a,k)=>a.map(x=>x*BigInt(k)),sub=(a,b)=>a.map((x,i)=>x-b[i]);
 function mul(a,b){const v=[0n,0n,0n,0n,0n];for(let i=0;i<3;i++)for(let j=0;j<3;j++)v[i+j]+=a[i]*b[j];for(let i=4;i>=3;i--){v[i-1]-=v[i];v[i-2]+=2n*v[i];v[i-3]+=v[i];}return v.slice(0,3);}
 function adj(a){const b=mul(a,h),c=mul(b,h),v=[b[1]*c[2]-b[2]*c[1],a[2]*c[1]-a[1]*c[2],a[1]*b[2]-a[2]*b[1]],n=mul(a,v);if(n[1]||n[2]||!n[0])throw Error('singular leading coefficient');return v;}
 const gd=(a,b)=>b?gd(b,a%b):a<0n?-a:a;
 const trim=a=>{while(a.length&&zero(a.at(-1)))a.pop();return a;},C=a=>zero(a)?[]:[a],A=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||O,b[i]||O))),S=(a,k)=>trim(a.map(x=>mul(x,k))),U=(a,b)=>A(a,S(b,I(-1)));
 function M(a,b){const v=Array.from({length:a.length+b.length},()=>O);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]=add(v[i+j],mul(a[i],b[j]));return trim(v);}
 const key=f=>f.map(z=>z.join(',')).join(';'),eq=(f,g)=>key(f)===key(g);
 function prim(f){if(!f.length)return [];let g=f;if(f.at(-1)[1]||f.at(-1)[2])g=S(f,adj(f.at(-1)));let d=g.flat().reduce(gd,0n);if(g.at(-1)[0]<0n)d=-d;return g.map(z=>z.map(w=>w/d));}
 const shift=(g,k)=>Array(k).fill(O).concat(g);
 function gcd(f,g){f=prim(f);g=prim(g);while(g.length){while(f.length>=g.length){let h=f.length-g.length;f=prim(U(S(f,g.at(-1)),shift(S(g,f.at(-1)),h)));}[f,g]=[g,f];}return f;}
 function quo(f,g){f=prim(f);g=prim(g);if(!g.length)throw Error('division by zero');let q=[];while(f.length>=g.length){const d=f.length-g.length,l=f.at(-1),c=g.at(-1);q=A(S(q,c),shift([l],d));f=U(S(f,c),shift(S(g,l),d));}if(f.length)throw Error('not divisible');return prim(q);}
 const sf=f=>f.length<2?f:quo(f,gcd(f,f.slice(1).map((z,i)=>sc(z,i+1)))),uniq=a=>[...new Map(a.filter(f=>f.length>=2).map(f=>[key(f),f])).values()];
 function restrict(L,expr){if(expr.some(f=>!f.length))return L;let a=uniq(expr.map(sf));return L===null?a:uniq(L.flatMap(f=>a.map(g=>gcd(f,g))));}
 function exclude(L,f){if(!f.length)return [];if(L===null)return L;return uniq(L.map(g=>quo(g,gcd(g,f))));}
 return {I,h,O,one,zero,add,sc,sub,mul,trim,C,A,S,U,M,key,eq,prim,gcd,quo,sf,uniq,restrict,exclude};
}

module.exports={seventhRealField};

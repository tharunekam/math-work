'use strict';
function rangeSecant(p,D,l,h){let a=0n,b=0n,c=0n,d=0n,k=D;for(let i=p.length-1;i>=0;i--){const na=k*p[i]+(a<0n?h:l)*a,nb=k*p[i]+(b<0n?l:h)*b,nc=a+(c<0n?h:l)*c,nd=b+(d<0n?l:h)*d;a=na;b=nb;c=nc;d=nd;k*=D;}return [c,d];}
function rootCorridors(polys,bits=112){
 const S=1n<<BigInt(bits),abs=a=>a<0n?-a:a,g=(a,b)=>b?g(b,a%b):abs(a),sg=a=>a<0n?-1n:a>0n?1n:0n,mx=(a,b)=>a>b?a:b;
 const trim=p=>{while(p.length&&!p.at(-1))p.pop();return p;},primitive=(p,lead=false)=>{trim(p);if(!p.length)return p;const d=p.reduce(g,0n)*(lead?sg(p.at(-1)):1n);return p.map(x=>x/d);};
 const add=(p,q)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)+(q[i]||0n))),scale=(p,x)=>trim(p.map(t=>t*x));
 function mul(p,q){const a=Array(p.length+q.length).fill(0n);for(const [i,x]of p.entries())for(const [j,y]of q.entries())a[i+j]+=x*y;return trim(a);}
 function rem(p,q){while(p.length>=q.length){const k=p.length-q.length,c=p.at(-1),l=q.at(-1);p=primitive(p.map((v,i)=>abs(l)*v-(i>=k?sg(l)*c*q[i-k]:0n)));}return p;}
 function gcd(a,b){while(b.length)[a,b]=[b,rem(a,b)];return primitive(a,true);}
 function divide(a,b){const out=Array(a.length-b.length+1).fill(0n);while(a.length>=b.length){const j=a.length-b.length,c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('nonintegral division');out[j]=c;a=trim(a.map((x,i)=>x-(i>=j?c*b[i-j]:0n)));}if(a.length)throw Error('polynomial does not divide');return out;}
 function power(p,n){let t=[1n];for(let i=0;i<n;i++)t=mul(t,p);return t;}
 const derivative=p=>p.slice(1).map((v,i)=>v*BigInt(i+1)),F=polys.map(p=>primitive(p.map(BigInt),true));let H=[1n];
 for(const f of F){if(f.length<2)throw Error('constant source eliminant');const q=divide(f,gcd(f,derivative(f)));H=mul(H,divide(q,gcd(H,q)));}
 const boundary=[0n,-1n,1n],G=divide(H,gcd(H,boundary)),carrier=mul(G,boundary),multipliers=F.map(f=>divide(power(carrier,f.length-1),f));
 function homogeneous(p,num,den){let acc=[],d=[1n];for(let i=p.length-1;i>=0;i--){d=mul(d,den);acc=add(mul(acc,num),scale(d,p[i]));}return acc;}
 function pos(p){if(!p.length||!p[0])return 0;const h=sg(p[0]);return p.every(v=>h*v>=0n)?Number(h):0;}
 function sturm(p){const seq=[p,derivative(p)];while(seq.at(-1).length){const q=rem(seq.at(-2),seq.at(-1)).map(v=>-v);if(!q.length)break;seq.push(q);}return seq;}
 function value(p,x){let z=0n,d=1n;for(let i=p.length-1;i>=0;i--){z=x*z+d*p[i];d*=S;}return z;}
 const seq=sturm(G),variation=x=>{let v=0,t=0n;for(const p of seq){const h=sg(value(p,x));if(h){if(t&&h!==t)v++;t=h;}}return v;},root=[];
 let end=(2n+G.map(abs).reduce(mx)/abs(G.at(-1)))*S;while(!pos(homogeneous(G,[end,1n],[S])))end*=2n;
 function isolate(l,r,vl,vr){if(vl===vr)return;if(vl-vr===1&&value(G,r)===0n){root.push([r-1n,r+1n]);return;}if(r-l<=1n){if(vl-vr!==1)throw Error('unresolved multiple roots');root.push([l-1n,r+1n]);return;}const m=(l+r)>>1n,u=variation(m);isolate(l,m,vl,u);isolate(m,r,u,vr);}
 isolate(0n,end,variation(0n),variation(end));root.sort((a,b)=>a[0]<b[0]?-1:1);
 const segments=[];
 function exclude(l,r){if(l>=r)throw Error('bad exclusion segment');const z=pos(homogeneous(G,[l,r],[S,S]));if(z){segments.push([String(l),String(r),z]);return;}if(r-l<=1n)throw Error('uncovered gap');const h=(l+r)>>1n;exclude(l,h);exclude(h,r);}
 let before=0n;const boxes=[];for(const [l,r]of root){if(l<=before||r>=end||l<=S&&S<=r)throw Error('root collisions at fixed scale');exclude(before,l);before=r;
    const n=G.length-1;let low=0n,high=0n;
    for(let i=1;i<=n;i++){const c=BigInt(i)*G[i]*S**BigInt(n-i),a=l**BigInt(i-1),b=r**BigInt(i-1);low+=c*(c>=0n?a:b);high+=c*(c>=0n?b:a);}
    if(low<=0n&&high>=0n)throw Error('uncertified unique root in corridor');
    const horner=rangeSecant(G,S,l,r);if(horner[0]<=0n&&horner[1]>=0n)throw Error('uncertified Horner secant');
    const signs=F.map(f=>pos(homogeneous(f,[l,r],[S,S])));boxes.push({l:String(l),r:String(r),slope:low>0n?1:-1,excludedSigns:signs});}
 exclude(before,end);
 return {bits,carrier:G.map(String),quotients:multipliers.map(p=>p.map(String)),segments,boxes,tail:[String(end),pos(homogeneous(G,[end,1n],[S]))]};
}
module.exports=rootCorridors;

function choose(n,k){let z=[];for(let x=0;x<(1<<n);x++)if(pc(x)===k)z.push(x);return z}
const pc=x=>{let n=0;while(x){x&=x-1;n++}return n};
const sum=a=>a.reduce((x,y)=>x+y,0);
function perm(a){if(a.length===0)return [[]];let ans=[];for(let i=0;i<a.length;i++)if(!i||a[i]!==a[i-1])for(let l of perm([...a.slice(0,i),...a.slice(i+1)]))ans.push([a[i],...l]);return ans}
function matrices(){let out=[];for(let m=0;m<19683;m++){let z=m,src=Array(6).fill(0),blank=0;for(let i=0;i<3;i++)for(let j=3;j<6;j++){let a=z%3;z=z/3|0;if(a===1)src[i]|=1<<j;else if(a===2)src[j]|=1<<i;else blank++}if(blank>1)continue;let c=src.map(pc),ex=c.map(i=>i<2?1:0);if(sum(ex)!==2||sum(c.map((x,j)=>x-2*(1-ex[j])))!==1-blank)continue;out.push({src,c,ex,blank});}return out}
function outer(good,a,b){let masks=[];let byu=Array.from(new Set(good));function run(i,aa,bb,hs,l){if(aa<0||bb<0)return;if(i===byu.length){if(aa===0&&bb===0)masks.push(l);return}let u=byu[i],k=good.filter(x=>x===u).length;for(let e11=0;e11<=Math.min(k,aa,bb);e11++)for(let e10=0;e10<=Math.min(k-e11,aa-e11);e10++)for(let e01=0;e01<=Math.min(k-e11-e10,bb-e11);e01++){let v=[[u,0,0,k-e11-e10-e01],[u,1,0,e10],[u,0,1,e01],[u,1,1,e11]].filter(v=>v[3]);run(i+1,aa-e11-e10,bb-e11-e01,hs,[...l,...v])}}run(0,a,b,0,[]);return masks}
const prof=[{a:[-2,-2,-2,-2,-1,-1],b:[2,1,1,0,0,0,0,0,0,0]},{a:[-2,-2,-2,-2,-1,-1],b:[-1,1,1,1,1,1,0,0,0,0]},{a:[-3,-2,-2,-1,-1,-1],b:[1,1,1,1,0,0,0,0,0,0]},{a:[-2,-2,-2,-2,-2,0],b:[1,1,1,1,0,0,0,0,0,0]}];
const sq=x=>x*(x-1)/2;
function pass(p,u,M,dA,gr) {
 let d=[dA,8-dA],{c,ex,blank}=M;
 let L=[],G=[],B=[],I=[],Q=[];
 for(let t=0;t<2;t++){let s=3*t, opp=3-s;
 let us=u.slice(s,s+3), cc=c.slice(opp,opp+3),x=sum(ex.slice(opp,opp+3)),y=2-x;
 let ell=sum(cc)-2*(3-x),a=d[t]-x;
 B[t]=1+2*d[t]-sum(us)-ell;I[t]=2*d[t]+y;
 let weights=sum(cc.map((k,i)=>k*u[opp+i]))+2*sum(gr.map((w)=>w[0]*(1-w[1+t])*w[3]));
 Q[t]=sum(us.map(k=>sq(k+1)));G[t]=5*B[t]-51-I[t]-Q[t]-weights; 
 L[t]=sum(cc.map(sq))+10-a;
 if(G[t]<0||G[t]>7)return 1;
 if(d[t]+L[t]<Math.max(18-2*G[t],17-G[t],10*G[t]-39))return 2;
 }
 let g=sum(G);if(g>7)return 3;
 let sf=sum(gr.map(([v,a,b,k])=>k*sq(4-2*a-2*b)));
 let test=42+7*g-8-4-3*sum(c.map(sq))-sum(c.map((k,i)=>k*(6+u[i]-k)));if(sf<test)return 4;
 let eW=120-sum(gr.map(([v,a,b,k])=>k*sq(2+v+2*(a+b))));if(eW>72)return 5;
 return {G,B,I,Q,L,eW};
}
function check(){
let maps=matrices(), cache=new Map, counts=prof.map(()=>Array(8).fill(0)), samples=[];
for(let p=0;p<4;p++)for(let u of perm(prof[p].a))for(let M of maps){let x=sum(M.ex.slice(3)),y=2-x;
for(let dA=2;dA<=6;dA++){let a=dA-x,b=8-dA-y;let ky=[p,a,b].join(',');if(!cache.has(ky))cache.set(ky,outer(prof[p].b,a,b));
for(let gr of cache.get(ky)){let res=pass(p,u,M,dA,gr);if(typeof res!=="number"){let z=endpoint(u,M,dA,gr,res);if(!z)res=6;else res.end=z.lens;}if(typeof res==='number')counts[p][res]++;else {counts[p][0]++;if(samples.length<2)samples.push({p,u,M,dA,gr,...res});}}}}
return {counts,samples};}
function endpoint(u,M,dA,gr,agg){let {G,B,I}=agg,c=M.c;let ss=[],lens=[];
for(let t=0;t<2;t++){let s=3*t,opp=3-s,d=t?8-dA:dA;
let x=sum(M.ex.slice(opp,opp+3)),wN=10-d+x,av=[];for(let v of gr)if(!v[1+t])for(let j=0;j<v[3];j++)av.push(v[0]);av.sort((x,y)=>x-y);
let cm=Array.from({length:3},(_,i)=>Array.from({length:3},(_,j)=>((M.src[opp+j]>>(s+i))&1)));
let z=[];for(let on0=0;on0<=d;on0++)for(let on1=0;on1<=d-on0;on1++){let om=[on0,on1,d-on0-on1];let h=om.map((a,i)=>d-a+M.ex[s+i]);let opts=[];
for(let i=0;i<3;i++){opts.push([]);let gu=u[s+i],pred=cm[i],sp=sum(pred),wp=sum(pred.map((a,j)=>a*u[opp+j]));for(let b=2;b<=7;b++)for(let g=0;g<=3-gu;g++){
 let inW=9-b-gu-sp,outW=6+gu-c[s+i], w=5*b-17-h[i]-sq(gu+1)-g-wp;
 if(inW<0||inW>wN||outW<0||outW+inW>10||b>2+3-sp-c[s+i]+10-inW-outW)continue;
 if(w<sum(av.slice(0,inW))||w>sum(inW?av.slice(-inW):[]))continue;
 opts[i].push({b,g,w,inW,outs:outW});}}
for(let A of opts[0])for(let D of opts[1])for(let F of opts[2]){let l=[A,D,F];if(sum(l.map(y=>y.b))!==B[t]||sum(l.map(y=>y.g))!==G[t])continue;let P=[];
for(let i=0;i<3;i++){let j=(i+1)%3,k=(i+2)%3,f=wN-l[i].inW+sum(cm[j].map((v,a)=>v*cm[k][a]));P.push(l[j].g+l[k].g+om[i]+f-6)}
if(P.some(x=>x<0))continue;
if(P.some((v,i)=>sum(P)-v>3+12*l[i].g))continue;
z.push({om,h,l,P});}}
ss.push(z);lens.push(z.length);if(!z.length)return null;}return {lens,ss}}

console.log(JSON.stringify(check()));

const z=n=>[BigInt(n),0n], add=(x,y)=>[x[0]+y[0],x[1]+y[1]], sub=(x,y)=>[x[0]-y[0],x[1]-y[1]], mul=(x,y)=>[x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1]];
const ph=[0n,1n], ip=[-1n,1n], rt=[-1n,2n], zero=z(0), one=z(1);
function powPhi(e){let a=one;for(let j=0;j<Math.abs(e);++j)a=mul(a,e<0?ip:ph);return a;}
function sg(a){return Number(a>0n)-Number(a<0n);}
function sign(x){const a=2n*x[0]+x[1],b=x[1];if(!a)return sg(b);if(!b||sg(a)===sg(b))return sg(a);return sg(a)*sg(a*a-5n*b*b);}
const cmp=(a,b)=>sign(sub(a,b));
const val=(x,axis)=>x===null?zero:axis===0?mul(rt,powPhi(x)):powPhi(2*x);
const upper=powPhi(2);
function allowed(k,p,i,j){const ss=i===null?[false,true]:[(2*k+i)%3!==0],tt=j===null?[false,true]:[(k+j)%3!==0];return ss.some(s=>tt.some(t=>(s||t)&&(1+Number(s)+Number(t))%2===p));}
function point(k,p,i,j){return{x:add(val(i,0),val(j,1)),indices:[i,j]};}
function finite(k,p,L){let pts=[];for(let a=-L-1;a<=4;++a)for(let b=-L-1;b<=3;++b){const i=a===-L-1?null:a,j=b===-L-1?null:b;if((i===null&&j===null)||!allowed(k,p,i,j))continue;pts.push(point(k,p,i,j));}pts.sort((x,y)=>cmp(x.x,y.x));let uniq=pts.filter((v,i)=>!i||cmp(v.x,pts[i-1].x)!==0);return uniq;}
const ratioCmp=(a,b,c,d)=>cmp(mul(a,d),mul(c,b)); // compares a/b with c/d
function top(k,p,L){const pts=finite(k,p,L);let best=null;for(let i=0;i+1<pts.length;i++){const a=pts[i],b=pts[i+1];if(cmp(b.x,one)<0||cmp(a.x,upper)>=0)continue;const hi=cmp(b.x,upper)<0?b.x:upper;if(!best||ratioCmp(a.x,hi,best.a.x,best.hi)<0)best={a,b,hi};}if(!best)throw Error("empty");return best;}
function tails(k,p,L,a,b){const disjoint=(x,y)=>cmp(y,a)<=0||cmp(x,b)>=0;
 if(cmp(val(5,0),b)<0||cmp(val(4,1),b)<0)throw Error("upper bound");
 const ds=val(-L-1,0),dt=val(-L-1,1);
 if(!disjoint(zero,add(ds,dt)))throw Error("both tails");
 for(let i=-L;i<=4;i++)if(allowed(k,p,i,null)&&!disjoint(val(i,0),add(val(i,0),dt)))throw Error("square tail");
 for(let j=-L;j<=3;j++)if(allowed(k,p,null,j)&&!disjoint(val(j,1),add(val(j,1),ds)))throw Error("linear tail");
 for(const q of finite(k,p,L))if(cmp(a,q.x)<0&&cmp(q.x,b)<0)throw Error("interior");
}
function solve(L){const all=[];for(let p=0;p<2;p++){let best=null;const bounds=[];for(let k=0;k<3;k++){const g=top(k,p,L);bounds.push({phase:k,a:g.a.x,b:g.hi});if(!best||ratioCmp(g.a.x,g.hi,best.a.x,best.hi)<0)best={...g,k};}tails(best.k,p,L,best.a.x,best.hi);all.push({parity:p,truncation:L,slab_bounds:bounds,winning_phase:best.k,left:best.a,right:best.b,c_num:sub(best.hi,best.a.x),c_den:best.hi});}return all;}
const results=solve(10);
console.log(JSON.stringify(results, (_, v) => typeof v === 'bigint' ? String(v) : v, 2));

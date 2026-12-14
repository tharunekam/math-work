function witness(){
const ps=[7,13,19,31,37],roots=ps.map(p=>Array.from({length:p},(_,i)=>i).filter(i=>(i*i+i+1)%p===0)),mod=(x,p)=>(x%p+p)%p,N=(x,y)=>x*x-x*y+y*y;
const A=[[-24,-30],[0,0],[1,0]],B=[[-1,-1],[0,1],[39,27]],W=A.concat(B),radius2=Math.max(...W.map(z=>N(...z)));
let eligible=z=>ps.every((p,i)=>[roots[i][0],0].includes(mod(z[0]+roots[i][0]*z[1],p))!==[roots[i][0],1].includes(mod(z[0]+roots[i][1]*z[1],p)));
let all=[];for(let x=-40;x<=40;x++)for(let y=-40;y<=40;y++)if(N(x,y)<=radius2&&eligible([x,y]))all.push([x,y]);if(all.length!==6||W.some(z=>!eligible(z)))throw Error("mask");
let M=A.map(a=>B.map(b=>N(a[0]-b[0],a[1]-b[1]))),palette=[...new Set(M.flat())].sort((a,b)=>a-b),D=Math.floor(Math.sqrt(4*radius2)),rs=ps.map((p,i)=>Array.from({length:p},(_,t)=>t).filter(t=>[roots[i][0],0].includes(t)!==[roots[i][0],1].includes(t)));
let crt=D+1;for(let mask=1;mask<32;mask++){let P=1,r=1;for(let i=0;i<5;i++)if(mask&(1<<i)){P*=ps[i];r*=rs[i].length}crt=Math.min(crt,Math.ceil((D+1)/P)*r)}
let upper=D*Math.floor(D/2)*Math.ceil(D/2),lower=ps.reduce((a,b)=>a*b,1);
if(!(D===69&&crt===4&&lower>upper&&palette.includes(1)))throw Error("certificate");
let actualPins=A.filter(a=>N(a[0]+1,a[1]+1)===N(a[0],a[1]-1));return {ps,roots,A,B,all,radius2,M,palette,D,rs,crt,crtCapped:Math.min(crt,A.length),vandermondeCap:2,upper,lower,actualPins,active:ps.map(p=>[p,palette.filter(L=>L%p===0)])};
}
console.log(JSON.stringify(witness(),null,2));

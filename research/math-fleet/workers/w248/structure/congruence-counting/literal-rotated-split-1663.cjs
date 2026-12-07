'use strict';
function physical(n,k,limit){
 const mod=x=>(x%n+n)%n,mul=([a,b,c,d],[e,f,g,h])=>[mod(a*e+b*g),mod(a*f+b*h),mod(c*e+d*g),mod(c*f+d*h)];
 const inv=([a,b,c,d])=>[d,mod(-b),mod(-c),a],key=([a,b,c,d])=>((a*n+b)*n+c)*n+d;
 if(!Number.isSafeInteger(n**4))throw Error('matrix key capacity');
 const M=[[0,n-1,1,0],[0,1,n-1,0],[1,1,0,1],[1,n-1,0,1]],labels=['S','s','T','t'],I=[1,0,0,1];
 const ball=[{x:I,d:0,w:1n,prev:-1,step:-1}],where=new Map([[key(I),0]]),blocks=[[0,1]];
 for(let h=0;h<Math.ceil(limit/2);h++){const [lo,hi]=blocks[h];
  for(let j=lo;j<hi;j++)for(let i=0;i<4;i++){const x=mul(ball[j].x,M[i]),q=key(x),a=where.get(q);
   if(a===undefined){where.set(q,ball.length);ball.push({x,d:h+1,w:ball[j].w,prev:j,step:i});}else if(ball[a].d===h+1)ball[a].w+=ball[j].w;
  }blocks.push([hi,ball.length]);}
 function word(i){let w='';while(i){const r=ball[i];w=labels[r.step]+w;i=r.prev;}return w;}
 const target=[mod(-k),mod(-1-k*k),1,mod(k)],out=[];
 for(const sign of [1,-1]){const g=target.map(z=>mod(sign*z));let answer=null;
  for(let h=0;h<=limit;h++){const a=Math.floor(h/2),b=h-a;let total=0n,cuts=0,w=null;
   for(let i=blocks[a][0];i<blocks[a][1];i++){const j=where.get(key(mul(inv(ball[i].x),g)));if(j===undefined||ball[j].d!==b)continue;
    total+=ball[i].w*ball[j].w;cuts++;if(w===null)w=word(i)+word(j);}
   if(!cuts)continue;const endpoint=[...w].reduce((x,ch)=>mul(x,M[labels.indexOf(ch)]),I);
   if(key(endpoint)!==key(g)||w.length!==h)throw Error('literal word');
   answer={sign,matrix:g,distance:h,cutVertices:cuts,words:total.toString(),example:w};break;
  }out.push(answer);}
 return {n,k,limit,signedHalfBall:ball.length,outputs:out};
}
if(require.main===module)console.log(JSON.stringify(physical(1663,50,37)));module.exports={physical};

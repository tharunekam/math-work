export function field81(){
 const digs=x=>Array.from({length:4},(_,i)=>Math.floor(x/3**i)%3),val=a=>a.slice(0,4).reduce((s,q,i)=>s+((q%3+3)%3)*3**i,0),all=Array.from({length:81},(_,i)=>digs(i));
 const add=(a,b)=>val(all[a].map((x,i)=>x+all[b][i])),neg=a=>val(all[a].map(x=>-x)),sub=(a,b)=>add(a,neg(b));
 const mult=(a,b)=>{const c=Array(7).fill(0);for(let i=0;i<4;i++)for(let j=0;j<4;j++)c[i+j]+=all[a][i]*all[b][j];for(let i=6;i>=4;i--)for(let j=i-4;j<i;j++)c[j]-=c[i];return val(c);};
 const m=Array.from({length:81},(_,a)=>Array.from({length:81},(_,b)=>mult(a,b))),pw=(a,k)=>{let n=1;for(let j=0;j<(k%80+80)%80;j++)n=m[n][a];return n;},z=neg(3);
 let gen;for(let v=2;v<81;v++)if(pw(v,40)!==1&&pw(v,16)!==1){gen=v;break;}
 if(pw(z,10)!==1||pw(z,5)===1||pw(z,2)===1)throw Error('wrong reduction of mu30');
 const logs=[-1];for(let i=0;i<80;i++)logs[pw(gen,i)]=i;
 return {add,sub,mul:(a,b)=>m[a][b],div:(a,b)=>m[a][pw(b,79)],z,pw,gen,logs};
}
export function prime3Strict(){
 const F=field81(),{add,sub,mul,div,z,pw,gen,logs}=F,ex=[];
 for(const h of [1,-1])for(const b of [2,3])for(const [x,y]of [[b,-4],[-4,b]])ex.push([h*x,h*y]);
 const special=new Set(ex.map(([b,q])=>pw(z,b)+","+pw(z,q)));const poss=(b,q)=>mul(b,q)===1||special.has(b+","+q);
 const raw=[];
 for(let b=2;b<81;b++)for(let c=b+1;c<81;c++){const roots=[1,b,c],options=[];
  for(let i=0;i<3;i++){const j=(i+1)%3,k=(i+2)%3,x=roots[i],u=div(roots[j],x),v=div(roots[k],x),qs=[];
   for(let q=2;q<81;q++){const y=mul(x,sub(1,q)),pu=poss(u,q),pv=poss(v,q);
    if(!(pu||pv)||(!pu&&y!==roots[j])||(!pv&&y!==roots[k]))continue;
    qs.push({q:logs[q],y:logs[y],pure:[pu,pv]});}
   options.push(qs);}
  if(options.every(q=>q.length))raw.push({bc:[logs[b],logs[c]],options});
 }return {primitive:gen,z30:logs[z],ex,raw};}

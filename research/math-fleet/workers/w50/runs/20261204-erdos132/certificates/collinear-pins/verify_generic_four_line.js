function fourLineGeneric(){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),zero=()=>Array(64).fill(0),scalar=(a,k)=>a.map(x=>x*k),plus=(a,b,e=1)=>a.map((x,i)=>x+e*b[i]),times=(a,b)=>{const v=zero();for(let i=0;i<64;i++)if(a[i])for(let j=0;j<64;j++)if(b[j]){if((i>>3)+(j>>3)>7||(i&7)+(j&7)>7)throw Error("degree overflow");v[i+j]+=a[i]*b[j];}return v;},lin=(a,b,c)=>{const v=zero();v[0]=a;v[8]=b;v[1]=c;return v;},primitive=a=>{const g=a.reduce(gcd,0),h=a.findLast(x=>x!==0);return g?a.map(x=>x/(Math.sign(h)*g)):a;};
 
 const S=[lin(0,0,0),lin(1,0,0),lin(0,1,0),lin(0,0,1)],L=[],one=lin(1,0,0),sq=x=>times(x,x),minus=(a,b)=>plus(a,b,-1),equal=(a,b)=>a.every((v,i)=>v===b[i]);
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)L.push(sq(minus(S[i],S[j])));
 const K=L.map(x=>[x,one]),tags=[],live=[];let raw=0,nonzero=0;
 function match(a,b){return equal(times(a[0],b[1]),times(b[0],a[1]));}
 function insert(n,d,A,r){raw++;const h=minus(times(L[r],sq(d)),sq(minus(n,times(d,S[A]))));if(h.every(x=>!x))return;nonzero++;
 const Sp=S.map(p=>[minus(times(d,plus(L[r],minus(sq(p),sq(S[A])))),scalar(times(n,minus(p,S[A])),2)),d]);
 const fresh=[];for(const v of Sp)if(!K.some(w=>match(v,w))&&!fresh.some(w=>match(v,w)))fresh.push(v);
 if(fresh.length>2)return;const x=[n,d],z=[h,sq(d)];if(live.some(p=>match(x,p.x)&&match(z,p.z)))return;
 const labels=fresh.map(v=>{let i=tags.findIndex(w=>match(v,w));if(i<0){i=tags.length;tags.push(v);}return i;});
 live.push({x,z,labels});}
 for(let A=0;A<4;A++)for(let B=A+1;B<4;B++)for(let r=0;r<6;r++){for(let t=0;t<6;t++)insert(plus(minus(L[r],L[t]),minus(sq(S[B]),sq(S[A]))),scalar(minus(S[B],S[A]),2),A,r);
 for(let i=0;i<4;i++)insert(plus(S[A],S[B]),lin(2,0,0),i,r);}
 let max=0,winner=[];for(let a=-1;a<tags.length;a++)for(let b=a;b<tags.length;b++){const w=live.filter(q=>q.labels.every(k=>k===a||k===b));if(w.length>max){max=w.length;winner=w.map(q=>q.labels);}}
 return {raw,nonzero,live:live.length,tags:tags.length,max,winner};
}
const r=fourLineGeneric();if(r.live!==264||r.max!==1)throw Error(JSON.stringify(r));console.log(JSON.stringify(r));

function verify(){
 const p=[1,3,9,27,81,243,729],N=2187,V=Array.from({length:N},(_,i)=>p.map(x=>Math.floor(i/x)%3));
 const enc=v=>v.reduce((s,x,j)=>s+x*p[j],0),norm=V.map(v=>v.find(x=>x)===2?enc(v.map(x=>2*x%3)):enc(v));
 const add=(a,b)=>(a%3+b%3)%3+3*((Math.floor(a/3)+Math.floor(b/3))%3);
 const neg=a=>add(a,a),mul=(a,b)=>((9+(a%3)*(b%3)-Math.floor(a/3)*Math.floor(b/3))%3)+3*((a%3*Math.floor(b/3)+b%3*Math.floor(a/3))%3);
 const square=a=>mul(a,a),cube=a=>mul(square(a),a),trace=a=>2*(a%3)%3;
 const cases=[
 [0,0,[0,1,12,13,27,28,42,43,63,64,84,85],[1,3,10,12]],
 [0,1,[0,1,12,13,27,28,42,43,63,64,84,85],[1,3,10,12]],
 [1,1,[0,4,10,14,27,31,38,39,55,59,92,93],[1,3,9,13]]
 ];
 const out=[];
 for(const [b,d,labels,H] of cases){
 function act(x,a){const u=x%9,v=Math.floor(x/9)%3,k=Math.floor(x/27)%9,t=Math.floor(x/243);return add(u,add(mul(a,k),add(neg(mul(square(a),t)),mul(mul(b,cube(a)),t))))+9*((v+trace(mul(mul(d,cube(a)),t)))%3)+27*add(k,mul(a,t))+243*t}
 const S=new Set(H);
 for(const i of labels){
 const t=[1,3,4,7][Math.floor(i/27)],u=Math.floor(i%27/3),v=i%3,x=u+9*v+243*t;
 for(let a=0;a<9;a++)S.add(norm[act(x,a)])
 }
 if(S.size!==112||[...S].some(x=>Array.from({length:9},(_,a)=>norm[act(x,a)]).some(y=>!S.has(y))))throw Error("invariance");
 const points=[...S],covered=new Set();
 for(let i=0;i<points.length;i++)for(let j=0;j<i;j++)for(const s of [1,2]){const z=norm[enc(V[points[i]].map((v,k)=>(v+s*V[points[j]][k])%3))];if(S.has(z))throw Error("not cap");covered.add(z)}
 if(covered.size!==981)throw Error("not complete");
 out.push({b,d,H,labels,shorts:S.size,covered:covered.size})
 }
 return out
}
console.log(JSON.stringify(verify(),null,2));

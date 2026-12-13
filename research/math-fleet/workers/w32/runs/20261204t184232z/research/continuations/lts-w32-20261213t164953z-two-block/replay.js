function replay(){
 const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], conj=a=>[a[0],-a[1]], norm=a=>a[0]**2+a[1]**2;
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
 const ck=(x)=>{if(!x)throw Error("assert")};
 function prime(t){for(let p=Math.max(5,t+((1-t)%4+4)%4);;p+=4){let yes=true;for(let d=2;d*d<=p;d++)if(p%d===0){yes=false;break}if(yes)for(let a=1;a*a<=p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [a,b]}}}
 const cases=[];for(const q of [4,6,8,10,12,16,20])for(const [mode,x,y] of [["compact",q,3*q],["intermediate",q,q*q],["high",2*q*q,3*q*q],["separated",5,q**3]]){let g=prime(x),h=prime(Math.max(y,norm(g)+1));while(norm(g)*norm(h)<=2*(q-1)**2)h=prime(norm(h)+1);cases.push([q,mode,g,h])}
 for(const q of [8,12,16,20])cases.push([q,"composite",mul([1,2],[2,3]),mul([1,4],[2,5])]);
 let out=[];
 for(const [q,mode,g,h] of cases){
  const a=mul(conj(g),h),b=conj(a),P=norm(a),s=q-1;
  const emb=(x,y,u,v)=>[a[0]*x-a[1]*y+b[0]*u-b[1]*v,a[1]*x+a[0]*y+b[1]*u+b[0]*v];
  let A=[],B=[],all=new Set(),radius4=0;const c0=emb(s,s,s,s);
  for(let x=0;x<q;x++)for(let y=0;y<q;y++)for(let u=0;u<q;u++)for(let v=0;v<q;v++){let z=emb(x,y,u,v);all.add(z.join(","));((x+y+u+v)%2?B:A).push(z);radius4=Math.max(radius4,(2*z[0]-c0[0])**2+(2*z[1]-c0[1])**2)}
  const n=A.length;ck(n===B.length&&n===q**4/2&&all.size===2*n&&P>2*s*s);
  let D=new Set(),V=new Set(),count=0,dg=0;
  for(let x=-s;x<=s;x++)for(let y=-s;y<=s;y++)for(let u=-s;u<=s;u++)for(let v=-s;v<=s;v++)if((x+y+u+v)%2){const z=emb(x,y,u,v),L=norm(z);ck(Number.isSafeInteger(L)&&L>0);V.add(z.join(","));D.add(L);dg=gcd(dg,L);count++}
  ck(dg===1);
  if(q<=6){let E=new Set();for(const [x,y] of A)for(const [u,v] of B)E.add((x-u)**2+(y-v)**2);ck(E.size===D.size&&[...E].every(L=>D.has(L)))}
  const side=q*q,C=new Set();for(let x=1-side;x<side;x++)for(let y=1-side;y<side;y++)if((x+y)%2)C.add(x*x+y*y);
  let Ls=new Map();for(let x=0;x<=q/2;x++)for(let y=0;y<=q/2;y++)if((x+y)%2){let L=x*x+y*y;Ls.set(L,1+(Ls.get(L)||0))}
  let L=0,r=0;for(const [k,t] of Ls)if(t>r||t===r&&k<L){L=k;r=t}
  out.push({q,mode,g,h,P,n,K:D.size,gridK:C.size,V:V.size,word_count:count,radius4,subperiod:radius4<4*P*P,selected_L:L,selected_lower:2*r,direct_edge_replay:q<=6});
 }
 return out;
}
console.log(JSON.stringify(replay()));

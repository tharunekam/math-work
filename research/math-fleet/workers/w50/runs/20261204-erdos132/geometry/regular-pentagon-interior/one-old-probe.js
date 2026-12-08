'use strict';
function pentagonOneOldProbe(hue,t){
 const p=65521,mod=x=>(x%p+p)%p,pow=(a,n)=>{let s=1;while(n){if(n&1)s=mod(s*a);a=mod(a*a);n=Math.floor(n/2);}return s;},inv=a=>{if(!a)throw Error('zero denominator');return pow(a,p-2);},g=mod(21009+inv(21009));if(mod(g*g+g-1))throw Error('split golden field');
 const k=mod(3+g),v=mod(-1-g),X=[2,g,v,v,g],Y=[0,1,g,mod(-g),p-1],T=[2,g,v],old=[mod(8-4*g),mod(8-4*v)],j=hue+1,e=mod(1+k*mod(t*t)),lam=mod(-2*mod(X[j]-2+mod(k*Y[j])*t)*inv(e)),w=[mod(X[j]+lam),mod(Y[j]+lam*t)];
 const base=[...old,...Array.from({length:4},(_,i)=>mod(old[hue]+2*mod(mod((2-X[i+1])*w[0])-mod(mod(k*Y[i+1])*w[1]))))];if(new Set(base).size!==6||base.includes(0))throw Error('nongeneric palette');
 let nu=2;while(pow(nu,(p-1)/2)!==p-1)nu++;const encode=(a,b=0)=>mod(a)+p*mod(b),split=x=>[x%p,Math.floor(x/p)],add=(x,y)=>{const [a,b]=split(x),[c,d]=split(y);return encode(a+c,b+d);},sub=(x,y)=>{const [a,b]=split(x),[c,d]=split(y);return encode(a-c,b-d);},scale=(x,c)=>{const [a,b]=split(x);return encode(a*c,b*c);},mul=(x,y)=>{const [a,b]=split(x),[c,d]=split(y);return encode(a*c+nu*mod(b*d),a*d+b*c);},dist=(a,b)=>{const x=sub(a[0],b[0]),y=sub(a[1],b[1]);return add(mul(x,x),scale(mul(y,y),k));};
 const sqrt=new Map();for(let a=0;a<=Math.floor(p/2);a++)sqrt.set(mod(a*a),a);
 function root(a){if(sqrt.has(a))return encode(sqrt.get(a));const q=mod(a*inv(nu));return encode(0,sqrt.get(q));}
 const pins=X.map((x,i)=>[x,Y[i]]),anchors=[...pins,w],points=new Map();
 function save(x,id){const key=x.join(','),to=anchors.map(y=>dist(x,y)),more=to.filter(z=>z!==0&&!base.includes(z));if(new Set(more).size>2)return;if(!points.has(key))points.set(key,{x,ids:[],fresh:[...new Set(more)]});points.get(key).ids.push(id);}
 anchors.forEach((x,i)=>save(x,['anchor',i]));save([0,0],['center']);
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let l=j+1;l<5;l++){
 const a=mod(2*(X[j]-X[i])),b=mod(2*k*(Y[j]-Y[i])),c=mod(2*(X[l]-X[i])),d=mod(2*k*(Y[l]-Y[i])),den=inv(mod(a*d-b*c));
 for(let A=0;A<6;A++)for(let B=0;B<6;B++)for(let C=0;C<6;C++){const L=mod(base[A]-base[B]),M=mod(base[A]-base[C]),z=[mod(mod(L*d-b*M)*den),mod(mod(a*M-L*c)*den)];if(dist(z,pins[i])===base[A])save(z,['three',i,j,l,A,B,C]);}}
 for(let i=0;i<5;i++)for(let j=0;j<3;j++)for(let h=0;h<6;h++){const D=mod(T[j]*T[j]-4+base[h]),sq=root(D);for(const sign of sq?[1,-1]:[1]){const r=scale(add(T[j],scale(sq,sign)),inv(2));save([scale(r,X[i]),scale(r,Y[i])],['axis',i,j,h,sign]);}}
 const arr=[...points.values()],ed=arr.map((a,i)=>arr.slice(0,i).map(b=>dist(a.x,b.x)));
 let max=6,nodes=0;function search(ch,start,colors){nodes++;max=Math.max(max,ch.length);for(let i=start;i<arr.length;i++){if(ch.length+arr.length-i<=max)break;const h=new Set(colors);for(const j of ch){const d=ed[i][j];if(!base.includes(d))h.add(d);if(h.size>2)break;}if(h.size<=2)search([...ch,i],i+1,h);}}
 search([0,1,2,3,4,5],6,new Set());return {hue,t,p,g,nu,base,points:arr,max,nodes};
}
module.exports={pentagonOneOldProbe};

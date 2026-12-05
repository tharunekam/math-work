function bfstrans(n){
 const k=Math.floor(n/2),key=q=>q.reduce((x,y)=>x*n+y,0),mod=x=>(x+n)%n;
 function next([a,b,c,d],j){
  return [[b,mod(-a),d,mod(-c)],[mod(-b),a,mod(-d),c],[a,mod(a+b),c,mod(c+d)],[a,mod(b-a),c,mod(d-c)]][j];
 }
 const e=[1,0,0,1],t=[1,k,0,1],seen=[new Map([[key(e),[-1,-1]]]),new Map([[key(t),[-1,-1]]])],wave=[[e],[t]];
 function word(m,i){let w=[];while(seen[i].get(m)[0]!==-1){let [p,j]=seen[i].get(m);w.push(j);m=p;}return w.reverse();}
 for(let depth=0;depth<k;depth++){
  const i=wave[0].length<=wave[1].length?0:1,tmp=[];
  for(let v of wave[i])for(let j=0;j<4;j++){
   const u=next(v,j),h=key(u);
   if(seen[i].has(h))continue;
   seen[i].set(h,[key(v),j]);tmp.push(u);
   if(seen[1-i].has(h))return [...word(h,0),...word(h,1).reverse().map(j=>j^1)].join('');
  }
  wave[i]=tmp;
 }
 throw Error('Translation generator path must exist by radius '+k);
}
import {readFileSync} from 'node:fs';
import {deepStrictEqual as eq} from 'node:assert';
const rows=JSON.parse(readFileSync(new URL('./translation-cycle-words.json',import.meta.url),'utf8'));
const small=JSON.parse(readFileSync(new URL('./even-small-spheres.json',import.meta.url),'utf8'));
const isometric=[],word=q=>Array(Math.abs(q)).fill(q<0?3:2);
function value(n,w){
  let a=1,b=0,c=0,d=1;const mod=x=>(x%n+n)%n;
  for(let j of w){
    if(j===0)[a,b,c,d]=[b,mod(-a),d,mod(-c)];
    else if(j===1)[a,b,c,d]=[mod(-b),a,mod(-d),c];
    else if(j===2)[b,d]=[mod(a+b),mod(c+d)];
    else if(j===3)[b,d]=[mod(b-a),mod(d-c)];
    else throw Error('letter');
  }return [a,b,c,d];
}
eq(rows.length,1198);
for(const [i,row] of rows.entries()){
  const n=row[0],k=Math.floor(n/2);eq(n,i+2);let w;
  if(row.length===2){
    eq(bfstrans(n),row[1]);
    w=Array.from(row[1],Number);if(w.length===k)isometric.push(n);
  }else{
    const [,p,qs,x,r]=row,h=qs.flatMap(q=>[...word(q),1]);
    const [a,,c]=value(n,h);eq(c,0);
    if(a!==p%n&&a!==n-p%n)throw Error('first column');
    w=[...h,...word(x),...h.slice().reverse().map(j=>j^1),...word(r)];
    if(w.length>=k)throw Error('shortcut is not strict');
  }
  eq(value(n,w),[1,k,0,1]);
}
eq(isometric,[...Array.from({length:51},(_,j)=>j+2),54,55,56,58]);
for(const [n,g] of small){
  if(n===2){eq(g.map(x=>x%2),[1,0,0,1]);continue;}
  const k=n/2;eq(g.map((x,i)=>x%2),g.map((_,i)=>Number(i===0)^Number(i===2)^Number(i===k)^Number(i===k+2)));
}
console.log('Translation isometry exactly for n=2..52,54,55,56,58; all 1198 finite words and 26 exceptional parity polynomials verified.');

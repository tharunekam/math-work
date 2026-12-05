const {enumerate}=require('./EnumerateColorFillings.cjs');
function mixed(n,Usize,O,need){
 const pc=x=>{x-=x>>>1&0x55555555;x=(x&0x33333333)+(x>>>2&0x33333333);return ((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24};
 const bit=x=>31-Math.clz32(x),all=(1<<18)-1;
 const st={n,Usize,need,fill:0,boards:0,dep:0,units:0,misses:0},V=[];
 function make(F,shift){let q=new Map;F.forEach((t,j)=>{let i=0,b=1<<(j+shift);for(let x=t;x;x&=x-1,i++){let z=t^(x&-x),r=q.get(z);if(!r){r=[0,0];q.set(z,r)}r[0]|=b;if(!(i&1))r[1]|=b}});return q}
 function add(F){V.push([F,make(F,Usize)])}
 for(let x=0;x<512;x++){
   if(Usize===17&&pc(x)===5)add([x]);
   if(Usize===13&&pc(x)===6)for(let p=x;p;p&=p-1){let F=[];for(let q=x;q;q&=q-1)if((q&-q)!==(p&-p))F.push(x^(q&-q));add(F)}
   if(Usize===7&&pc(x)===7)for(let A=x;A;A=(A-1)&x)if(pc(A)===3){let F=[];for(let p=A;p;p&=p-1)for(let q=x^A;q;q&=q-1)F.push(x^(p&-p)^(q&-q));for(let i=0;i<F.length;i++)add(F.filter((_,j)=>i!==j))}
 }
 function determinant(M){
   let a=M.map(r=>r.slice()),prev=1;
   for(let j=0;j<a.length-1;j++){
     let i=j;while(i<a.length&&!a[i][j])i++;if(i===a.length)return 0;
     [a[i],a[j]]=[a[j],a[i]];let p=a[j][j];
     for(i=j+1;i<a.length;i++)for(let k=j+1;k<a.length;k++){
       let x=p*a[i][k]-a[i][j]*a[j][k];if(!Number.isSafeInteger(x)||x%prev)throw Error('Bareiss');a[i][k]=x/prev;
     }
     prev=p;
   }
   return Math.abs(a.at(-1).at(-1));
 }
 function audit(rows,skip){
   st.boards++;let p=new Int32Array(18),rk=0,ds=[],rest=[];
   for(let i=0;i<rows.length;i++)if(i!==skip){let r=rows[i],x=r[0];while(x){let j=bit(x);if(p[j])x^=p[j];else{p[j]=x;rk++;break}}
    if(pc(r[0])===2)ds.push(r);rest.push(r)}
   if(rk<18){st.dep++;return}
   const comps=[],roots=[];let waiting=all,gauge=0;
   while(waiting){let seen=waiting&-waiting,last=0;roots.push(seen);while(last!==seen){last=seen;for(let [m,pos] of ds)if((m&seen)&&(m&~seen)){const b=m&~seen,o=m&seen;let sign=1^Number(!!(pos&b))^Number(!!(pos&o))^Number(!!(gauge&o));if(sign)gauge|=b;seen|=b}}comps.push(seen);waiting^=seen}
   function check(s){
     let vals=[];for(let [m,pos] of rest){let v=comps.map(c=>pc(c&m)-2*pc((s^pos)&c&m));if(v.some(x=>x!==0))vals.push(v)}
     let chosen=[];
     function select(i){if(chosen.length===comps.length)return determinant(chosen)===1;for(let j=i;j<=vals.length-(comps.length-chosen.length);j++){chosen.push(vals[j]);if(select(j+1))return true;chosen.pop()}return false}
     return select(0);
   }
   if(check(gauge)){st.units++;return}
   let rootMask=roots.reduce((s,x)=>s|x,0);
   for(let s=1;s<=all;s++)if(!(s&rootMask)){
      let valid=true;for(let k=0;k<comps.length&&valid;k++){let v=roots[k],old=0;while(v!==old){old=v;for(let [m,pos] of ds)if((m&v)&&pc(m&(s^pos))===1)v|=m}valid=v===comps[k]}
      if(valid&&check(s)){st.units++;return}
   }
   st.misses++;if(st.misses===1)st.first=rest;
 }
 enumerate(n,O,Usize,Usize>=13,F=>{
   st.fill++;const U=make(F,0),selected=new Set(F),base=[];
   for(let [id,r] of U)if(pc(r[0])>=2)base.push(id);
   for(let [G,Y] of V){if(G.some(t=>selected.has(t)))continue;
     let keys=base.slice();for(let [id,r] of Y)if(pc(r[0])>=2&&(!U.has(id)||pc(U.get(id)[0])<2))keys.push(id);
     if(keys.length<need)continue;if(keys.length>need+1)throw Error('color budget');
     let rows=keys.map(id=>{let x=U.get(id)||[0,0],y=Y.get(id)||[0,0];return [x[0]|y[0],x[1]|y[1]]});
     if(rows.length===need)audit(rows,-1);else for(let j=0;j<rows.length;j++)audit(rows,j);
   }
 });
 return st;
}
module.exports={mixed};
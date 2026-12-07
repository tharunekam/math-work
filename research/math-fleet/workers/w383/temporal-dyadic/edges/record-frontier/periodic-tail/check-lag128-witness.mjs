function direct(seed,p){
 const x=BigInt(seed),L=x.toString(2).length+2*p+1;
 let current=Array.from({length:L},(_,i)=>Number((x>>BigInt(i))&1n));
 const initial=current.slice();
 for(let n=0;n<p;n++){
  let next=new Array(L);
  for(let i=0;i<L;i++)next[i]=current[i]^((i?current[i-1]:0)|(i>1?current[i-2]:0));
  current=next;
 }
 return {width:initial.lastIndexOf(1)+1,first_defect:initial.findIndex((x,i)=>i>=2&&x===initial[i-1]),first_difference:current.findIndex((x,i)=>x!==initial[i])};
}
console.log(direct("0x1cad7b3233bb1e5284230c83ea56d15e366fe2cfb457ce44d1e8c81db1ef3bf664fd10ae32756f132a3a72933c5a4bff1b5a905ec92a731b4deb226e55f2fd192ad18a8b409b4b540d6c738f8ed97626e47912cc3bc5211b23eed3f8df0dab671ec24bacaec18387a8759d47f1bb732cb0e12878d273523a605efee5bafe957c2924e7dd049ac0ae38ccd7987d02dbb5c9e67464113857d72e1c1eadf45f505e4c630b002121",128));

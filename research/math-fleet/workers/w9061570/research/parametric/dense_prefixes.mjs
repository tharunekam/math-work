export function densePrefixRows(limit){
  const mark=new Uint16Array(Math.floor(limit/2)+1),rows=[];
  for(let p=3;p*p<=limit;p+=2)if(!mark[p>>1])
    for(let f=p*p;f<=limit;f+=2*p)if(!mark[f>>1])mark[f>>1]=p;
  for(let f=3;f<=limit;f+=2){if(f%5===0)continue;let v=f,c="";
    while(v>1){const p=mark[v>>1]||v;let e=0;do{v/=p;e++;}while(v%p===0);c+=String(p)+String(e);}
    if(c.length>String(f).length)continue;
    const C=Number(c);if(100*C<f&&f<=10000*(C+1))rows.push([f,c]);
  }
  return rows;
}
export function normExponentGcd(code){
  let n=Number(code);if(!Number.isSafeInteger(n))throw Error("unsafe code");
  const val={};for(let p=2;p*p<=n;p++)while(n%p===0){val[p]=(val[p]||0)+1;n/=p;}
  if(n>1)val[n]=1;let g=Math.abs((val[2]||0)-(val[5]||0));
  for(const [p,f] of Object.entries(val))if(p!=="2"&&p!=="5"){
    let e=f;while(e)[g,e]=[e,g%e];
  }
  return g;
}

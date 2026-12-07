function independentF81(){
  const digits=n=>[n%3,Math.floor(n/3)%3,Math.floor(n/9)%3,Math.floor(n/27)%3];
  const pack=a=>a.reduceRight((v,c)=>3*v+((c%3)+3)%3,0);
  // X^4 + X + 2 is primitive; the cycle length below independently checks this.
  const timesX=n=>{const [a,b,c,d]=digits(n);return pack([-2*d,a-d,b,c]);};
  const p=[1],l=new Map([[1,0]]);for(let i=1;i<80;i++){let y=timesX(p.at(-1));if(l.has(y)||y===0)throw Error('bad primitive polynomial');l.set(y,i);p.push(y);}
  if(timesX(p.at(-1))!==1)throw Error('generator product');const mod=n=>(n%80+80)%80;
  const diff=p.map(y=>{const d=digits(y).map(v=>-v);d[0]++;return l.get(pack(d));});
  const all=[];
  for(const f of [1,3,7,9]){
   const e=8*f,special=new Set();
   for(const k of [2,3])for(const sign of [-1,1])for(const [i,j] of [[k,-4],[-4,k]])special.add(mod(i*sign*e)+','+mod(j*sign*e));
   const ok=(j,q)=>mod(j+q)===0||special.has(j+','+q);
   let histogram=[0,0,0,0];
   for(let a=1;a<80;a++)for(let b=a+1;b<80;b++){const rays=[0,a,b];let arms=0;
    for(const i of [0,1,2]){const x=rays[i],u=mod(rays[(i+1)%3]-x),v=mod(rays[(i+2)%3]-x);
     for(let q=1;q<80;q++){const su=ok(u,q),sv=ok(v,q),y=diff[q];
       if((su||sv)&&(su||y===u)&&(sv||y===v)){arms++;break;}
     }
    }histogram[arms]++;
   }all.push({zetaExponent:e,histogram});
  }return {prime:3,poly:[2,1,0,0,1],generator:3,cases:3081,reductions:all};
}
console.log(JSON.stringify(independentF81(),null,2));

function cloneWord(w,which){
 const rows=which.map((i,a)=>which.reduce((m,j,b)=>m|((w.rows[i]>>j&1)<<b),0)),h0=new Set(w.holes),holes=[];let E=0,A=0;
 for(let a=0;a<which.length;a++)for(let b=a+1;b<which.length;b++){
   const i=which[a],j=which[b];A+=(w.rows[i]>>j&1)+(w.rows[j]>>i&1);
   for(let c=b+1;c<which.length;c++){const k=which[c],T=[i,j,k],D=new Set(T);let h,e;
     if(D.size===3){const m=T.reduce((q,v)=>q|1<<v,0);h=h0.has(m);e=!h&&!T.some(v=>T.every(z=>v===z||(w.rows[v]>>z&1)));}
     else if(D.size===1){h=true;e=false;}
     else{let [x,y]=[...D];if(T.filter(v=>v===x).length===1)[x,y]=[y,x];e=!!(w.rows[x]>>y&1);h=!e&&!(w.rows[y]>>x&1);}
     if(e)E++;if(h)holes.push(1<<a|1<<b|1<<c);
   }
 }return {E,H:holes.length,A,F:E-holes.length,rows,holes};
}
function wordSearch(w,n,seed=1){
 const v=w.rows.length,table=Array.from({length:v},()=>Array.from({length:v},()=>new Int8Array(v))),h0=new Set(w.holes);
 for(let i=0;i<v;i++)for(let j=0;j<v;j++)for(let k=0;k<v;k++){
   const T=[i,j,k],D=new Set(T);let s;
   if(D.size===3){s=h0.has((1<<i)|(1<<j)|(1<<k))?-1:T.some(x=>T.every(y=>y===x||(w.rows[x]>>y&1)))?0:1;}
   else if(D.size===1)s=-1;else{let [x,y]=[...D];if(T.filter(u=>u===x).length===1)[x,y]=[y,x];s=(w.rows[x]>>y&1)?1:(w.rows[y]>>x&1)?0:-1;}
   table[i][j][k]=s;
 }
 let best=-1,maxWord=null;function rand(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)/4294967296;}
 for(let rep=0;rep<100;rep++){let word=Array.from({length:n},(_,i)=>rep===0?i%v:Math.floor(rand()*v));
   for(let step=0;step<100;step++){let choices=[],max=-Infinity;for(let i=0;i<n;i++){const s=new Int16Array(v);for(let j=0;j<n;j++)if(j!==i)for(let k=j+1;k<n;k++)if(k!==i){let a=word[j],b=word[k];for(let x=0;x<v;x++)s[x]+=table[x][a][b];}
     for(let x=0;x<v;x++)if(x!==word[i]){let d=s[x]-s[word[i]];if(d>max){max=d;choices=[];}if(d===max)choices.push([i,x]);}
   }if(max<0||max===0&&step>=18)break;let [i,x]=choices[Math.floor(rand()*choices.length)];word[i]=x;}
   let F=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)F+=table[word[a]][word[b]][word[c]];
   if(F>best){best=F;maxWord=word.slice();}
 }
 const result=cloneWord(w,maxWord);if(result.F!==best)throw Error('word scoring');return {word:maxWord,...result};
}module.exports={cloneWord,wordSearch};

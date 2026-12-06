function unxz(input,consume,options={}){
 const n=input.length;let p=0;
 function next(){if(p>=n)throw Error('Truncated XZ stream');return input[p++];}
 function need(ok,msg){if(!ok)throw Error(msg+' at '+p);}
 function variable(){let a=0,b=1,v;do{v=next();a+=(v&127)*b;b*=128;}while(v&128);return a;}
 for(const v of [253,55,122,88,90,0])need(next()===v,'XZ signature');
 const flag0=next(),flag1=next(),checkLen=[0,4,4,4,8,8,8,16,16,16,32,32,32,64,64,64][flag1&15];
 need(flag0===0&&flag1<16,'XZ stream flags');p+=4;let total=0,blockCount=0;
 while(p<n){const header=p,hs=(next()+1)*4;if(hs===4)break;
   const flags=next();need((flags&63)===0,'Single LZMA2 filter required');
   if(flags&64)variable();if(flags&128)variable();
   need(variable()===33&&variable()===1,'XZ LZMA2 filter');const prop=next();
   need(prop<=40,'dictionary property');const dictBytes=prop===40?4294967295:(2+(prop&1))*2**((prop>>>1)+11);
   p=header+hs;const dataStart=p;
   const window=new Uint8Array(Math.min(dictBytes,options.maxDictionary??(128<<20)));let pos=0,filled=0,dictPos=0,partStart=0;
   let out=new Uint8Array(65536),used=0,blockSize=0;
   function emit(b){window[pos++]=b;if(pos===window.length)pos=0;filled=Math.min(filled+1,window.length);dictPos++;out[used++]=b;if(used===out.length){consume(out);out=new Uint8Array(65536);used=0;}}
   function behind(dist){need(dist<filled&&dist>=0,'LZMA distance');let i=pos-dist-1;if(i<0)i+=window.length;return window[i];}
   const probs=n=>{const a=new Uint16Array(n);a.fill(1024);return a;};
   const lengthModel=()=>({choice:probs(2),low:probs(16*8),mid:probs(16*8),high:probs(256)});
   let lc,lp,pb,state,rep,isMatch,isRep,isG0,isG1,isG2,rep0Long,slots,smallDist,align,literal,normalLength,repeatLength;
   function resetState(){state=0;rep=[0,0,0,0];isMatch=probs(12*16);isRep=probs(12);isG0=probs(12);isG1=probs(12);isG2=probs(12);rep0Long=probs(12*16);slots=probs(4*64);smallDist=probs(114);align=probs(16);literal=probs(768*(1<<(lc+lp)));normalLength=lengthModel();repeatLength=lengthModel();}
   for(;;){
    const control=next();if(!control)break;
    if(control===1||control===2){const size=next()*256+next()+1;if(control===1){pos=0;filled=0;dictPos=0;}for(let i=0;i<size;i++)emit(next());blockSize+=size;continue;}
    need(control>=128,'LZMA2 chunk control');
    const usize=((control&31)*65536+next()*256+next())+1,csize=next()*256+next()+1;
    if(control>=224){pos=0;filled=0;dictPos=0;}
    if(control>=192){let x=next();lc=x%9;x=(x/9)|0;lp=x%5;pb=(x/5)|0;need(lc+lp<=4&&pb<=4,'LZMA model properties');}
    if(control>=160){need(pb!==undefined,'Missing LZMA model');resetState();}
    const end=p+csize;need(next()===0,'Range coder header');let code=next()*16777216+next()*65536+next()*256+next(),range=4294967295;
    function norm(){if(range<16777216){range*=256;code=code*256+next();}}
    function bit(a,i){const pr=a[i],bound=(range>>>11)*pr;if(code<bound){range=bound;a[i]=pr+((2048-pr)>>>5);norm();return 0;}range-=bound;code-=bound;a[i]=pr-(pr>>>5);norm();return 1;}
    function tree(a,base,depth){let s=1;for(let i=0;i<depth;i++)s=s*2+bit(a,base+s);return s-(1<<depth);}
    function rev(a,base,depth){let s=1,k=0;for(let i=0;i<depth;i++){const v=bit(a,base+s);s=s*2+v;k+=v*2**i;}return k;}
    function direct(count){let v=0;for(let i=0;i<count;i++){range=Math.floor(range/2);const k=+(code>=range);if(k)code-=range;v=v*2+k;norm();}return v;}
    function len(h,ps){if(!bit(h.choice,0))return 2+tree(h.low,8*ps,3);if(!bit(h.choice,1))return 10+tree(h.mid,8*ps,3);return 18+tree(h.high,0,8);}
    let done=0;while(done<usize){
     const ps=dictPos&((1<<pb)-1),idx=state*16+ps;
     if(!bit(isMatch,idx)){const previous=filled?behind(0):0,ctx=(((dictPos&((1<<lp)-1))<<lc)+(previous>>>(8-lc)))*768;let s=1;
      if(state>=7){let match=behind(rep[0]);while(s<256){const m=(match>>>7)&1;match=(match<<1)&255;const v=bit(literal,ctx+256*(1+m)+s);s=2*s+v;if(m!==v)break;}}
      while(s<256)s=2*s+bit(literal,ctx+s);emit(s-256);state=state<4?0:state<10?state-3:state-6;done++;continue;
     }
     let length;
     if(bit(isRep,state)){if(!bit(isG0,state)){if(!bit(rep0Long,idx)){state=state<7?9:11;emit(behind(rep[0]));done++;continue;}}
      else {let k;if(!bit(isG1,state))k=1;else k=bit(isG2,state)?3:2;const d=rep[k];for(let i=k;i>0;i--)rep[i]=rep[i-1];rep[0]=d;}
      length=len(repeatLength,ps);state=state<7?8:11;
     }else{rep[3]=rep[2];rep[2]=rep[1];rep[1]=rep[0];length=len(normalLength,ps);state=state<7?7:10;
      const slot=tree(slots,64*Math.min(length-2,3),6);let dist=slot;
      if(slot>=4){const k=(slot>>>1)-1;dist=(2+(slot&1))*2**k;if(slot<14)dist+=rev(smallDist,dist-slot-1,k);else dist+=direct(k-4)*16+rev(align,0,4);}rep[0]=dist;
     }
     need(done+length<=usize,'LZMA2 uncompressed size');for(let i=0;i<length;i++)emit(behind(rep[0]));done+=length;
    }
    need(p<=end,'LZMA2 compressed size');p=end;blockSize+=usize;
   }
   if(used)consume(out.subarray(0,used));total+=blockSize;blockCount++;
   const dataLength=p-dataStart;p+=(4-dataLength%4)%4+checkLen;
 }
 return {total,blockCount};
}

// Exact signed S,T sphere counts by parallel cyclic shifts on primitive first rows.
// The quotient graph identifies only g and -g. Signed counts use the established
// exact -T^k distance 1 + d_Q(S T^k). All other lifts have projective distance.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <queue>
#include <functional>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Matrix = std::array<int,4>;

struct Bezout { int gcd, x, y; };
static Bezout bezout(int a, int b) {
    if (!b) return {a,1,0};
    const auto v=bezout(b,a%b);
    return {v.gcd,v.y,v.x-(a/b)*v.y};
}
static int mod(int a,int n) { int r=a%n; return r<0?r+n:r; }
static Word order(int n) {
    Word v=Word(n)*n*n;
    int m=n;
    for(int p=2;p<=m;++p) if(m%p==0) {
        v=v/(p*p)*(p*p-1);
        do { m/=p; } while(m%p==0);
    }
    return v;
}

struct Row { std::uint16_t a,b,c,d,multiplicity; }; // (c,d) is the second row at phase 0.
struct Point { int row,phase,direction; };
struct Shift { int row,segment; };
struct Segment { int word,bit; };
struct Ball {
    std::vector<Word> bits;
    std::vector<std::uint16_t> count;
    Ball(size_t rows,int stride):bits(rows*stride),count(rows){}
};

class Quotient {
    int n,words,stride,tail,side;
    Word mask;
    std::vector<int> rank;
    std::vector<Row> rows;
    std::vector<std::array<Shift,3>> shifts;
    std::vector<Segment> segments;

    Point locate(Matrix z) const {
        int a=mod(z[0],n),b=mod(z[1],n);
        int u=(2*a>n)?-1:1, v=(2*b>n)?-1:1;
        int code=rank[std::min(a,n-a)*side+std::min(b,n-b)];
        if(!code) throw std::logic_error("nonprimitive row");
        int i=code-1;
        // Central sign and conjugation by diag(1,-1) act on the two rows
        // as (u*a,v*b) and (v*c,u*d). The shear parameter acquires sign u*v.
        int t=mod(rows[i].d*v*z[2]-rows[i].c*u*z[3],n);
        return {i,t,u*v};
    }
    Matrix decode(int i,int t) const {
        const auto &v=rows[i];
        return {v.a,v.b,mod(v.c+t*v.a,n),mod(v.d+t*v.b,n)};
    }
    bool contains(const Ball &ball,Point point) const {
        return (ball.bits[size_t(point.row)*stride+point.phase/64]>>(point.phase%64))&1;
    }
    void pad(Word *row) const {
        if(words==1) return;
        if(!tail) { row[words]=row[0]; return; }
        row[words-1]=(row[words-1]&mask)|(row[0]<<tail);
        row[words]=(row[0]>>(64-tail))|(row[1]<<tail);
    }
    static Word reverse_bits(Word x) {
        x=((x>>1)&0x5555555555555555ULL)|((x&0x5555555555555555ULL)<<1);
        x=((x>>2)&0x3333333333333333ULL)|((x&0x3333333333333333ULL)<<2);
        x=((x>>4)&0x0f0f0f0f0f0f0f0fULL)|((x&0x0f0f0f0f0f0f0f0fULL)<<4);
        return __builtin_bswap64(x);
    }
    Word rotate(const Word *row,Segment s,bool reverse,int padding) const {
        Word val;
        if(words==1) {
            val=!s.bit?row[0]:(row[0]>>s.bit)|(row[0]<<(n-s.bit));
        } else {
            val=!s.bit?row[s.word]:(row[s.word]>>s.bit)|(row[s.word+1]<<(64-s.bit));
        }
        return reverse?reverse_bits(val)>>padding:val;
    }
    // In verification mode with dst==nullptr, return as soon as a gap remains.
    int mergeRow(int i,const Word *self,const Word *u,const Word *v,const Word *w,Word *dst) const {
        const auto &moves=shifts[i];
        const auto *sx=segments.data()+size_t(moves[0].segment)*words;
        const auto *sy=segments.data()+size_t(moves[1].segment)*words;
        const auto *sz=segments.data()+size_t(moves[2].segment)*words;
        const bool xr=moves[0].segment>=n,yr=moves[1].segment>=n,zr=moves[2].segment>=n;
        int count=0;
        for(int j=0;j<words;++j) {
            const Word valid=(j==words-1)?mask:~Word(0);
            int padding=(j==words-1&&tail)?64-tail:0;
            Word val=(self[j]|rotate(u,sx[j],xr,padding)|rotate(v,sy[j],yr,padding)
                    |rotate(w,sz[j],zr,padding))&valid;
            if(dst) {
                dst[j]=val;
                count+=__builtin_popcountll(val);
            } else if(val!=valid) return -1;
        }
        return dst?count:n;
    }

    // A T move stays inside a fixed first-coordinate block. An S move transposes
    // the two coordinate blocks. Cache only processed rows still needed later.
    struct StreamMemory {
        std::vector<int> slot;
        std::vector<Word> cache,zero;
        std::vector<std::uint16_t> oldCount;
    };

    StreamMemory planStream() const {
        StreamMemory memory;
        const int nr=int(rows.size());
        std::vector<int> last(nr);
        std::iota(last.begin(),last.end(),0);
        for(int i=0;i<nr;++i) for(const auto &edge:shifts[i])
            last[edge.row]=std::max(last[edge.row],i);
        using Interval=std::pair<int,int>;
        std::priority_queue<Interval,std::vector<Interval>,std::greater<Interval>> busy;
        std::vector<int> available;
        int slots=0;
        memory.slot.resize(nr);
        for(int i=0;i<nr;++i) {
            while(!busy.empty()&&busy.top().first<i) {
                available.push_back(busy.top().second);
                busy.pop();
            }
            int id;
            if(available.empty()) id=slots++;
            else {id=available.back();available.pop_back();}
            memory.slot[i]=id;
            busy.emplace(last[i],id);
        }
        memory.cache.resize(size_t(slots)*stride);
        memory.zero.resize(stride);
        memory.oldCount.resize(nr);
        return memory;
    }

    bool finishesNext(const Ball &ball) const {
        auto row=[&](int j){return ball.bits.data()+size_t(j)*stride;};
        for(int i=0;i<int(rows.size());++i) {
            int x=shifts[i][0].row,y=shifts[i][1].row,z=shifts[i][2].row;
            if(ball.count[i]==n||ball.count[x]==n||ball.count[y]==n||ball.count[z]==n) continue;
            if(ball.count[i]+ball.count[x]+ball.count[y]+ball.count[z]<n) return false;
            if(mergeRow(i,row(i),row(x),row(y),row(z),nullptr)!=n) return false;
        }
        return true;
    }

    Word extendStream(Ball &ball,StreamMemory &memory) const {
        memory.oldCount=ball.count;
        Word reached=0;
        for(int i=0;i<int(rows.size());++i) {
            int x=shifts[i][0].row,y=shifts[i][1].row,z=shifts[i][2].row;
            const auto &counts=memory.oldCount;
            Word *dst=ball.bits.data()+size_t(i)*stride;
            if(counts[i]>0&&counts[i]<n)
                std::copy_n(dst,stride,memory.cache.data()+size_t(memory.slot[i])*stride);
            if(counts[i]==n||counts[x]==n||counts[y]==n||counts[z]==n) {
                if(counts[i]!=n) {
                    std::fill_n(dst,words,~Word(0));
                    dst[words-1]&=mask;
                    pad(dst);
                }
                ball.count[i]=n;
            } else if(counts[i]||counts[x]||counts[y]||counts[z]) {
                auto old=[&](int j)->const Word* {
                    if(counts[j]==0) return memory.zero.data();
                    if(j<=i) return memory.cache.data()+size_t(memory.slot[j])*stride;
                    return ball.bits.data()+size_t(j)*stride;
                };
                ball.count[i]=mergeRow(i,old(i),old(x),old(y),old(z),dst);
                pad(dst);
            }
            reached+=Word(rows[i].multiplicity)*ball.count[i];
        }
        return reached;
    }
    Word extend(const Ball &old,Ball &next) const {
        Word reached=0;
        #pragma omp parallel for reduction(+:reached) schedule(static)
        for(int i=0;i<static_cast<int>(rows.size());++i) {
            const auto &moves=shifts[i];
            int x=moves[0].row,y=moves[1].row,z=moves[2].row;
            const int oldCount=old.count[i];
            Word *dst=next.bits.data()+size_t(i)*stride;
            if(oldCount==n||old.count[x]==n||old.count[y]==n||old.count[z]==n) {
                if(next.count[i]!=n) {
                    std::fill(dst,dst+words,~Word(0));
                    dst[words-1]&=mask;
                    pad(dst);
                }
                next.count[i]=n;
            } else if(oldCount||old.count[x]||old.count[y]||old.count[z]) {
                const auto *self=old.bits.data()+size_t(i)*stride;
                const auto *u=old.bits.data()+size_t(x)*stride;
                const auto *v=old.bits.data()+size_t(y)*stride;
                const auto *w=old.bits.data()+size_t(z)*stride;
                next.count[i]=mergeRow(i,self,u,v,w,dst);
                pad(dst);
            }
            // Empty source plus three empty neighbors implies the older destination
            // was already empty, by monotonicity of the nested metric balls.
            reached+=Word(rows[i].multiplicity)*next.count[i];
        }
        return reached;
    }
    template<class T> static void write_list(const std::vector<T>& v) {
        std::cout<<'[';
        for(size_t i=0;i<v.size();++i) { if(i) std::cout<<','; std::cout<<v[i]; }
        std::cout<<']';
    }
public:
    explicit Quotient(int modulus):n(modulus),words((n+63)/64),stride(words+1),tail(n%64),
        side(n/2+1),mask(tail?(Word(1)<<tail)-1:~Word(0)),rank(side*side) {
        Word projectiveRows=0;
        for(int a=0;a<side;++a) for(int b=0;b<side;++b) {
            auto u=bezout(a,b),v=bezout(u.gcd,n);
            if(v.gcd!=1) continue;
            int c=mod(-u.y*v.x,n),d=mod(u.x*v.x,n);
            if(mod(a*d-b*c,n)!=1) throw std::logic_error("bad section");
            int multiplicity=(mod(2*a,n)&&mod(2*b,n))?2:1;
            rows.push_back({std::uint16_t(a),std::uint16_t(b),std::uint16_t(c),
                            std::uint16_t(d),std::uint16_t(multiplicity)});
            projectiveRows+=multiplicity;
            rank[a*side+b]=int(rows.size());
        }
        if(2*projectiveRows*n!=order(n)) throw std::logic_error("wrong group order");
        rows.shrink_to_fit();
        shifts.reserve(rows.size());
        for(const auto &s:rows) {
            std::array<Matrix,3> images={{{s.b,-s.a,s.d,-s.c},
                {s.a,s.a+s.b,s.c,s.c+s.d},{s.a,s.b-s.a,s.c,s.d-s.c}}};
            std::array<Shift,3> image{};
            for(int j=0;j<3;++j) {
                Point dest=locate(images[j]); bool reverse=dest.direction<0;
                image[j]={dest.row,dest.phase+(reverse?n:0)};
            }
            shifts.push_back(image);
        }
        segments.resize(size_t(2*n)*words);
        for(int offset=0;offset<n;++offset) for(int j=0;j<words;++j) {
            int pos=(offset+64*j)%n;
            segments[size_t(offset)*words+j]={pos/64,pos%64};
            int valid=std::min(64,n-64*j);
            int back=mod(offset-64*j-valid+1,n);
            segments[size_t(n+offset)*words+j]={back/64,back%64};
        }
    }
    bool run(bool streaming) const {
        auto started=std::chrono::steady_clock::now();
        Ball ball(rows.size(),stride),next(streaming?0:rows.size(),stride);
        StreamMemory memory;
        if(streaming) memory=planStream();
        Point identity=locate({1,0,0,1});
        ball.bits[size_t(identity.row)*stride+identity.phase/64]=Word(1)<<(identity.phase%64);
        ball.count[identity.row]=1;
        pad(ball.bits.data()+size_t(identity.row)*stride);
        std::vector<Point> pure(n),rotated(n);
        std::vector<int> pd(n,-1),rd(n,-1);
        for(int k=0;k<n;++k) {
            pure[k]=locate({1,k,0,1});rotated[k]=locate({0,-1,1,k});
        }
        Word total=order(n)/2,ballSize=1;
        std::vector<Word> projected{1};
        for(int depth=0;;++depth) {
            for(int k=0;k<n;++k) {
                if(pd[k]<0&&contains(ball,pure[k])) pd[k]=depth;
                if(rd[k]<0&&contains(ball,rotated[k])) rd[k]=depth;
            }
            if(ballSize==total) break;
            if(streaming&&finishesNext(ball)) {
                projected.push_back(total-ballSize);
                for(int k=0;k<n;++k) {
                    if(pd[k]<0) pd[k]=depth+1;
                    if(rd[k]<0) rd[k]=depth+1;
                }
                break;
            }
            Word newSize=streaming?extendStream(ball,memory):extend(ball,next);
            if(newSize<=ballSize||newSize>total) throw std::logic_error("ball count");
            projected.push_back(newSize-ballSize);
            ballSize=newSize;
            if(!streaming) std::swap(ball,next);
        }
        std::vector<Word> full(projected.size()+1);
        for(size_t i=0;i<projected.size();++i) full[i]=2*projected[i];
        for(int k=0;k<n;++k) {
            if(pd[k]<0||rd[k]<0) throw std::logic_error("unreached fiber");
            --full[pd[k]]; ++full[rd[k]+1];
        }
        if(!full.back()) full.pop_back();
        if(std::accumulate(full.begin(),full.end(),Word(0))!=2*total)
            throw std::logic_error("signed reconstruction");
        int signedD=int(full.size())-1;
        std::vector<Matrix> terminal;
        const Ball &penultimate=streaming?ball:next;
        if(full.size()==projected.size()) {
            for(size_t i=0;i<rows.size();++i) if(penultimate.count[i]<n) {
                for(int t=0;t<n;++t) if(!contains(penultimate,{int(i),t,1})) {
                    Matrix a=decode(int(i),t);
                    const bool translation=a[2]==0&&(a[0]==1||a[0]==n-1)&&a[3]==a[0];
                    if(translation) continue;
                    for(int reflect=0;reflect<rows[i].multiplicity;++reflect) {
                        Matrix physical=a;
                        if(reflect) {physical[1]=mod(-a[1],n);physical[2]=mod(-a[2],n);}
                        terminal.push_back(physical);
                        for(int &v:physical) v=mod(-v,n);
                        terminal.push_back(physical);
                    }
                }
            }
        }
        for(int k=0;k<n;++k) {
            if(pd[k]==signedD) terminal.push_back({1,k,0,1});
            if(rd[k]+1==signedD) terminal.push_back({n-1,mod(-k,n),0,n-1});
        }
        std::sort(terminal.begin(),terminal.end());
        if(terminal.size()!=full.back()||std::adjacent_find(terminal.begin(),terminal.end())!=terminal.end())
            throw std::logic_error("terminal cardinality");
        int fall=-1,rise=-1;
        for(size_t i=1;i<full.size();++i) {
            if(full[i]<full[i-1]&&fall<0) fall=int(i)-1;
            if(full[i]>full[i-1]&&fall>=0) { rise=int(i)-1;break; }
        }
        std::cout<<"{\"n\":"<<n<<",\"order\":"<<2*total<<",\"signed\":";
        write_list(full);std::cout<<",\"projective\":";write_list(projected);
        std::cout<<",\"translation_distances\":";write_list(pd);
        std::cout<<",\"rotated_translation_distances\":";write_list(rd);
        std::cout<<",\"terminal\":[";
        for(size_t i=0;i<terminal.size();++i) {if(i)std::cout<<',';const auto &a=terminal[i];
            std::cout<<'['<<a[0]<<','<<a[1]<<','<<a[2]<<','<<a[3]<<']';}
        std::cout<<"],\"violation\":";
        if(rise<0) std::cout<<"null"; else std::cout<<'['<<fall<<','<<rise<<']';
        std::cout<<",\"elapsed_ms\":"<<std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now()-started).count()<<"}"<<std::endl;
        return rise>=0;
    }
};
int main(int argc,char** argv) {
    if(argc<2) return 64;
    const bool streaming=std::string(argv[1])=="--stream";
    if(streaming&&argc<3) return 64;
    for(int i=streaming?2:1;i<argc;++i) {
        int n=std::stoi(argv[i]);
        if(n<3||n>6000) return 64;
        if(Quotient(n).run(streaming)) return 2;
    }
}

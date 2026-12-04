#include <array>
#include <algorithm>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

template<unsigned Limbs> struct WideCount {
    std::array<std::uint64_t,Limbs> words{};
    WideCount()=default;
    WideCount(std::uint64_t n){words[0]=n;}
    WideCount& operator+=(const WideCount& other){
        std::uint64_t carry=0;
        for(unsigned i=0;i<Limbs;++i){
            std::uint64_t sum;
            bool c1=__builtin_add_overflow(words[i],other.words[i],&sum);
            bool c2=__builtin_add_overflow(sum,carry,&words[i]);
            carry=c1||c2;
        }
        if(carry)throw std::overflow_error("exact crossing count overflow");
        return *this;
    }
    explicit operator bool() const {
        return std::any_of(words.begin(),words.end(),[](auto x){return x!=0;});
    }
    bool operator!=(const WideCount& x) const{return words!=x.words;}
    WideCount operator<<(int shift)const{
        if(shift<0||static_cast<unsigned>(shift)>=64*Limbs)throw std::overflow_error("width");
        WideCount dest;
        for(unsigned i=0;i+shift/64<Limbs;++i){
            dest.words[i+shift/64]|=words[i]<<(shift%64);
            if(shift%64 && i+shift/64+1<Limbs)dest.words[i+shift/64+1]|=words[i]>>(64-shift%64);
        }
        return dest;
    }
};
using Count=WideCount<CROSSING_LIMBS>;
inline std::string decimal(Count x){
    std::string s;
    do{
        std::uint64_t rem=0;
        for(int i=CROSSING_LIMBS-1;i>=0;--i){
            unsigned __int128 v=(static_cast<unsigned __int128>(rem)<<64)|x.words[i];
            x.words[i]=static_cast<std::uint64_t>(v/10);
            rem=static_cast<std::uint64_t>(v%10);
        }
        s.push_back('0'+rem);
    }while(x);
    std::reverse(s.begin(),s.end());
    return s;
}

// Direct-index pages are allocated only if some key ever visits them.
// Counts are dense over the currently active keys, independent of addresses.
struct WideLayer {
    static constexpr unsigned page_bits=8, page_size=1<<page_bits;
    explicit WideLayer(std::size_t size):pages((size+page_size-1)/page_size,-1){}
    int& slot(int key){
        int& address=pages[key>>page_bits];
        if(address<0){
            address=static_cast<int>(slots.size());
            slots.resize(slots.size()+page_size,-1);
        }
        return slots[address+(key&(page_size-1))];
    }
    void add(int key,const Count& count){
        auto& index=slot(key);
        if(index<0){
            index=static_cast<int>(active.size());
            active.push_back(key); counts.push_back(count);
        }else counts[index]+=count;
    }
    void clear(){
        for(int key:active)slot(key)=-1;
        active.clear();counts.clear();
    }
    std::vector<int> pages,slots,active;
    std::vector<Count> counts;
};

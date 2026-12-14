import SafeCompCert.Testing.DomTypingCheck
import SafeCompCert.Testing.FastLZDomSpec
import SafeCompCert.CsemDirect.FastLZ.PreCoverComp
import SafeCompCert.CsemDirect.FastLZ.PreCoverDec
import SafeCompCert.CsemDirect.FastLZ.PreCoverNegative
import SafeCompCert.CsemDirect.FastLZ.PreCoverZero

open Lean Elab Command SafeCompCert.Testing.DomTypingCheck

namespace SafeCompCert.Testing.FastLZDomAllow

def config : SafeCompCert.Testing.DomTypingCheck.Config where
  prefixes := [`SafeCompCert.Testing.FastLZ]
  expectMods := [`SafeCompCert.Testing.FastLZDomSpec]
  witnessMods := [`SafeCompCert.CsemDirect.FastLZ.PreCoverComp,
    `SafeCompCert.CsemDirect.FastLZ.PreCoverDec,
    `SafeCompCert.CsemDirect.FastLZ.PreCoverNegative,
    `SafeCompCert.CsemDirect.FastLZ.PreCoverZero]
  aliases := [`SafeCompCert.Testing.FastLZSpec.IsIntC]
  allow := [
    { dom := `SafeCompCert.Testing.FastLZSpec.CompressDom
      clause := "SafeCompCert.FastLZRef.IsBytes s"
      category := "(ii-def)"
      evidence := "the List Nat encoding of uint8_t data: a Mint8unsigned load is below 256, and \
        BytesAt.bytes of CompressBuffersC is the same clause, so no C call is excluded" },
    { dom := `SafeCompCert.Testing.FastLZSpec.CompressDom
      clause := "1 ≤ s.length"
      category := "(ii-def)"
      evidence := "case selection, not a restriction of any compressor: length 0 and length < 0 \
        are their own statements of record for every compressor (the Zero and Negative \
        cases of Testing.FastLZCsem, INT_MIN included), so the cases partition \
        the int lengths up to the cap entry below" },
    { dom := `SafeCompCert.Testing.FastLZSpec.CompressDom
      clause := "s.length + s.length / 32 + 2 ≤ 2147483647"
      category := "(ii-strong)"
      evidence := "the one substantive restriction: the C takes every positive int length under \
        the buffer contract, this domain stops at n + n / 32 + 2 <= INT_MAX (n <= \
        2082408383) so the returned size is the true non-negative int instead of a \
        wrapped, possibly negative one, as CompressBuffersC.len_int records; the \
        uncovered interval is 2082408384..2147483647. Weaker condition: n <= \
        2147483647 alone. Estimated cost: a separate track of several days re-auditing \
        every use of len_int (both encoders' return conversion and capacity \
        arithmetic, the wrappers, coverage, the corollaries that read the size back), \
        redoing that arithmetic modulo 2^32, and re-running the gates -- for a \
        statement certifying a negative compressed size no client can use" },
    { dom := `SafeCompCert.Testing.FastLZSpec.DecompressDom
      clause := "SafeCompCert.FastLZRef.IsBytes d.fst"
      category := "(ii-def)"
      evidence := "the List Nat encoding of uint8_t data, as for CompressDom; no other condition \
        on the bytes, corrupt, truncated and unknown-level streams included" },
    { dom := `SafeCompCert.Testing.FastLZSpec.DecompressDom
      clause := "2 ≤ d.fst.length"
      category := "(ii-def)"
      evidence := "case selection: length < 2 is the rejected statement of record of the \
        dispatcher and of each decoder (the DecompressRejected cases of \
        Testing.FastLZCsem), the fixed C guard being length < 2 || maxout < 0" },
    { dom := `SafeCompCert.Testing.FastLZSpec.DecompressDom
      clause := "d.fst.length ≤ 2147483647"
      category := "(ii-def)"
      evidence := "the Nat form of the int parameter length: INT_MAX is not an unsigned width, so \
        this is not recognised as C typing, but a Nat length above it is no int \
        argument of fastlz_decompress, fastlz1_decompress or fastlz2_decompress" },
    { dom := `SafeCompCert.Testing.FastLZSpec.DecompressDom
      clause := "d.snd ≤ 2147483647"
      category := "(ii-def)"
      evidence := "the Nat form of the int parameter maxout, likewise; non-negative is the Nat \
        itself, and maxout < 0 is the rejected case of each decoder" },
    { dom := `SafeCompCert.Testing.FastLZSpec.InvalidLevelDom
      clause := "z ≠ 1"
      category := "(ii-def)"
      evidence := "case selection: level 1 is the buffer, zero and negative statements of record \
        of fastlz_compress_level (Testing.FastLZCsem); with the other entry every \
        int level is in exactly one case family" },
    { dom := `SafeCompCert.Testing.FastLZSpec.InvalidLevelDom
      clause := "z ≠ 2"
      category := "(ii-def)"
      evidence := "case selection: level 2 is the buffer, zero and negative statements of record \
        of fastlz_compress_level (Testing.FastLZCsem); with the other entry every \
        int level is in exactly one case family" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzCompressLevelZeroDom
      clause := "z = 0"
      category := "(ii-def)"
      evidence := "case selection, the one length 0 of fastlz_compress_level at levels 1 and 2: a \
        positive length is its buffer case (up to the CompressDom cap) and a negative \
        one its negative case, both statements of record in Testing.FastLZCsem" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzCompressZeroDom
      clause := "z = 0"
      category := "(ii-def)"
      evidence := "case selection, the one length 0 of fastlz_compress: a positive length is its \
        buffer case (up to the CompressDom cap) and a negative one its negative case, \
        both statements of record in Testing.FastLZCsem" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz1CompressZeroDom
      clause := "z = 0"
      category := "(ii-def)"
      evidence := "case selection, the one length 0 of fastlz1_compress: a positive length is its \
        buffer case (up to the CompressDom cap) and a negative one its negative case, \
        both statements of record in Testing.FastLZCsem" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz2CompressZeroDom
      clause := "z = 0"
      category := "(ii-def)"
      evidence := "case selection, the one length 0 of fastlz2_compress: a positive length is its \
        buffer case (up to the CompressDom cap) and a negative one its negative case, \
        both statements of record in Testing.FastLZCsem" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzCompressLevelNegativeDom
      clause := "z < 0"
      category := "(ii-def)"
      evidence := "case selection: every negative int length of fastlz_compress_level at levels 1 \
        and 2, INT_MIN included; 0 is its zero case and a positive length its buffer \
        case (up to the CompressDom cap), both statements of record in \
        Testing.FastLZCsem" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzCompressNegativeDom
      clause := "z < 0"
      category := "(ii-def)"
      evidence := "case selection: every negative int length of fastlz_compress, INT_MIN \
        included; 0 is its zero case and a positive length its buffer case (up to the \
        CompressDom cap), both statements of record in Testing.FastLZCsem" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz1CompressNegativeDom
      clause := "z < 0"
      category := "(ii-def)"
      evidence := "case selection: every negative int length of fastlz1_compress, INT_MIN \
        included; 0 is its zero case and a positive length its buffer case (up to the \
        CompressDom cap), both statements of record in Testing.FastLZCsem" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz2CompressNegativeDom
      clause := "z < 0"
      category := "(ii-def)"
      evidence := "case selection: every negative int length of fastlz2_compress, INT_MIN \
        included; 0 is its zero case and a positive length its buffer case (up to the \
        CompressDom cap), both statements of record in Testing.FastLZCsem" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzDecompressRejectedDom
      clause := "d.fst < 2 ∨ d.snd < 0"
      category := "(ii-def)"
      evidence := "the fixed C guard of fastlz_decompress verbatim (length < 2 || maxout < 0, \
        before any dereference); its complement over int pairs is that function's \
        buffer case in Testing.FastLZCsem, so the two cases are every pair of \
        ints under the buffer contract where one is needed" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz1DecompressRejectedDom
      clause := "d.fst < 2 ∨ d.snd < 0"
      category := "(ii-def)"
      evidence := "the fixed C guard of fastlz1_decompress verbatim (length < 2 || maxout < 0, \
        before any dereference); its complement over int pairs is that function's \
        buffer case in Testing.FastLZCsem, so the two cases are every pair of \
        ints under the buffer contract where one is needed" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz2DecompressRejectedDom
      clause := "d.fst < 2 ∨ d.snd < 0"
      category := "(ii-def)"
      evidence := "the fixed C guard of fastlz2_decompress verbatim (length < 2 || maxout < 0, \
        before any dereference); its complement over int pairs is that function's \
        buffer case in Testing.FastLZCsem, so the two cases are every pair of \
        ints under the buffer contract where one is needed" }]
  types := [
    { dom := `SafeCompCert.Testing.FastLZSpec.InvalidLevelDom, term := "z",
      ref := .param "fastlz_compress_level" "level" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzCompressLevelZeroDom, term := "z",
      ref := .param "fastlz_compress_level" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzCompressZeroDom, term := "z",
      ref := .param "fastlz_compress" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz1CompressZeroDom, term := "z",
      ref := .param "fastlz1_compress" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz2CompressZeroDom, term := "z",
      ref := .param "fastlz2_compress" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzCompressLevelNegativeDom, term := "z",
      ref := .param "fastlz_compress_level" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzCompressNegativeDom, term := "z",
      ref := .param "fastlz_compress" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz1CompressNegativeDom, term := "z",
      ref := .param "fastlz1_compress" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz2CompressNegativeDom, term := "z",
      ref := .param "fastlz2_compress" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzDecompressRejectedDom, term := "d.fst",
      ref := .param "fastlz_decompress" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.FastlzDecompressRejectedDom, term := "d.snd",
      ref := .param "fastlz_decompress" "maxout" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz1DecompressRejectedDom, term := "d.fst",
      ref := .param "fastlz1_decompress" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz1DecompressRejectedDom, term := "d.snd",
      ref := .param "fastlz1_decompress" "maxout" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz2DecompressRejectedDom, term := "d.fst",
      ref := .param "fastlz2_decompress" "length" },
    { dom := `SafeCompCert.Testing.FastLZSpec.Fastlz2DecompressRejectedDom, term := "d.snd",
      ref := .param "fastlz2_decompress" "maxout" }]

#eval show CommandElabM Unit from
  SafeCompCert.Testing.DomTypingCheck.report "fastlz" config

end SafeCompCert.Testing.FastLZDomAllow

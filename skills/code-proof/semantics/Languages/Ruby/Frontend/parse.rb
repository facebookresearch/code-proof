require "json"
require "prism"

def encode(value)
  case value
  when Prism::Node
    fields = value.deconstruct_keys(nil)
    {
      "kind" => value.class.name.delete_prefix("Prism::").delete_suffix("Node"),
      "location" => {
        "start" => value.location.start_offset,
        "length" => value.location.length,
        "line" => value.location.start_line,
        "column" => value.location.start_column
      },
      "fields" => fields.reject { |key, _| key == :location || key == :node_id }
                      .transform_keys(&:to_s).transform_values { |item| encode(item) }
    }
  when Prism::Location
    {"start" => value.start_offset, "length" => value.length, "line" => value.start_line, "column" => value.start_column}
  when Array
    value.map { |item| encode(item) }
  when Hash
    value.transform_keys(&:to_s).transform_values { |item| encode(item) }
  when Symbol
    value.to_s
  when Integer, String, TrueClass, FalseClass, NilClass
    value
  else
    {"unsupported_field_type" => value.class.name}
  end
end

begin
  path = ARGV.fetch(0)
  source = File.binread(path)
  result = Prism.parse(source)
  print JSON.generate({"engine" => RUBY_ENGINE, "version" => RUBY_VERSION, "revision" => RUBY_REVISION, "platform" => RUBY_PLATFORM, "prism" => Prism::VERSION, "success" => result.success?, "errors" => result.errors.map { |error| {"message" => error.message, "line" => error.location.start_line, "column" => error.location.start_column} }, "ast" => encode(result.value)})
rescue StandardError => error
  warn "parse helper failure: #{error.class}: #{error.message}"
  exit 2
end
